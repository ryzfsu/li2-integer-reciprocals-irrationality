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

def q11EdgeS005G006082E0U : Rat := ((11383922524483295387521 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082E0LogArgument : Rat := ((242728948014048999182947315277607073562525441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082E0AtanArgument : Rat := ((11383922524483295387521 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082E0U_exact : q11EdgeS005G006082X = q11EdgeS005G006082E0U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E0U = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11383922524483295387521 : Int) * 9314763485464078645000 = (11383922524483295387521 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082X = q11EdgeS005G006082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G006082E0LogArgument_exact : q11EdgeS005G006082E0U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082E0LogArgument := by
  have hBridge1 : q11EdgeS005G006082E0U = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11383922524483295387521 : Int) * (11383922524483295387521 : Int) * (86764818790134910858443924638745036025000000 : Int) = (129593692043438125071724815277607073562525441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E0U * q11EdgeS005G006082E0U) = N3.frac (129593692043438125071724815277607073562525441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0U ^ 2) = (q11EdgeS005G006082E0U * q11EdgeS005G006082E0U) := pow_two q11EdgeS005G006082E0U
  have hBridge8 : (q11EdgeS005G006082E0U ^ 2) = N3.frac (129593692043438125071724815277607073562525441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((129593692043438125071724815277607073562525441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (242728948014048999182947315277607073562525441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082E0U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (242728948014048999182947315277607073562525441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082E0LogArgument = N3.frac (242728948014048999182947315277607073562525441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (242728948014048999182947315277607073562525441 : Int) * 86764818790134910858443924638745036025000000 = (242728948014048999182947315277607073562525441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082E0U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082E0AtanArgument_exact : q11EdgeS005G006082E0U / q11EdgeS005G006082Y = q11EdgeS005G006082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G006082E0U = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11383922524483295387521 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (11383922524483295387521 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E0U / q11EdgeS005G006082Y) = N3.frac (11383922524483295387521) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082E0AtanArgument = N3.frac (11383922524483295387521) (10636505815850000000000) := by simp only [q11EdgeS005G006082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11383922524483295387521 : Int) * 10636505815850000000000 = (11383922524483295387521 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082E0U / q11EdgeS005G006082Y) = q11EdgeS005G006082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082E0LogK : Int := 2
def q11EdgeS005G006082E0LogDown : Rat := ((768984781103 : Rat) / 1099511627776)
def q11EdgeS005G006082E0LogUp : Rat := ((48061548819 : Rat) / 68719476736)
def q11EdgeS005G006082E0LogY : Rat := ((-330526846673 : Rat) / 1868496408879)
theorem q11EdgeS005G006082E0LogK_exact : logRed q11EdgeS005G006082E0LogArgument = q11EdgeS005G006082E0LogK := by
  have hBridge1 : q11EdgeS005G006082E0LogArgument = N3.frac (242728948014048999182947315277607073562525441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (33541937800974393112758311224895147229044161 : Int) * 242728948014048999182947315277607073562525441 + (-93835259386364000225701462278631559274271027 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082E0LogArgument.num = (242728948014048999182947315277607073562525441 : Int) ∧ q11EdgeS005G006082E0LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (33541937800974393112758311224895147229044161) (-93835259386364000225701462278631559274271027) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 242728948014048999182947315277607073562525441 := by decide +kernel
  have hInt6 : (242728948014048999182947315277607073562525441 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 242728948014048999182947315277607073562525441 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 86764818790134910858443924638745036025000000 := by decide +kernel
  have hInt9 : (86764818790134910858443924638745036025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 86764818790134910858443924638745036025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (347059275160539643433775698554980144100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (242728948014048999182947315277607073562525441 : Int) * 1 * (347059275160539643433775698554980144100000000 : Int) = (242728948014048999182947315277607073562525441 : Int) * 86764818790134910858443924638745036025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082E0LogArgument / pow2z (2 : Int)) = N3.frac (242728948014048999182947315277607073562525441) (347059275160539643433775698554980144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (347059275160539643433775698554980144100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (242728948014048999182947315277607073562525441 : Int) * 3 ≤ (4 : Int) * 347059275160539643433775698554980144100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (347059275160539643433775698554980144100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 347059275160539643433775698554980144100000000 ≤ (242728948014048999182947315277607073562525441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 145 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 242728948014048999182947315277607073562525441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G006082E0LogDown_exact : rdn (q11EdgeS005G006082E0LogArgument / pow2z q11EdgeS005G006082E0LogK) = q11EdgeS005G006082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G006082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E0LogArgument = N3.frac (242728948014048999182947315277607073562525441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (347059275160539643433775698554980144100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (242728948014048999182947315277607073562525441 : Int) * 1 * (347059275160539643433775698554980144100000000 : Int) = (242728948014048999182947315277607073562525441 : Int) * 86764818790134910858443924638745036025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E0LogArgument / pow2z q11EdgeS005G006082E0LogK) = N3.frac (242728948014048999182947315277607073562525441) (347059275160539643433775698554980144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (347059275160539643433775698554980144100000000 : Nat) := by decide +kernel
  have hInt17 : (768984781103 : Int) * 347059275160539643433775698554980144100000000 ≤ (242728948014048999182947315277607073562525441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (242728948014048999182947315277607073562525441 : Int) * 1099511627776 < ((768984781103 : Int)+1) * 347059275160539643433775698554980144100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082E0LogArgument / pow2z q11EdgeS005G006082E0LogK)) = N3.frac (768984781103) 1099511627776 := root129_rdn_cert (768984781103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082E0LogDown = N3.frac (768984781103) (1099511627776) := by simp only [q11EdgeS005G006082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (768984781103 : Int) * 1099511627776 = (768984781103 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082E0LogArgument / pow2z q11EdgeS005G006082E0LogK)) = q11EdgeS005G006082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082E0LogUp_exact : rup (q11EdgeS005G006082E0LogArgument / pow2z q11EdgeS005G006082E0LogK) = q11EdgeS005G006082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G006082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E0LogArgument = N3.frac (242728948014048999182947315277607073562525441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (347059275160539643433775698554980144100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (242728948014048999182947315277607073562525441 : Int) * 1 * (347059275160539643433775698554980144100000000 : Int) = (242728948014048999182947315277607073562525441 : Int) * 86764818790134910858443924638745036025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E0LogArgument / pow2z q11EdgeS005G006082E0LogK) = N3.frac (242728948014048999182947315277607073562525441) (347059275160539643433775698554980144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (347059275160539643433775698554980144100000000 : Nat) := by decide +kernel
  have hInt17 : ((768984781104 : Int)-1) * 347059275160539643433775698554980144100000000 < (242728948014048999182947315277607073562525441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (242728948014048999182947315277607073562525441 : Int) * 1099511627776 ≤ (768984781104 : Int) * 347059275160539643433775698554980144100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082E0LogArgument / pow2z q11EdgeS005G006082E0LogK)) = N3.frac (768984781104) 1099511627776 := root129_rup_cert (768984781104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082E0LogUp = N3.frac (48061548819) (68719476736) := by simp only [q11EdgeS005G006082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (768984781104 : Int) * 68719476736 = (48061548819 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082E0LogArgument / pow2z q11EdgeS005G006082E0LogK)) = q11EdgeS005G006082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082E0LogY_exact : logCoordinate q11EdgeS005G006082E0LogDown = q11EdgeS005G006082E0LogY := by
  have hBridge1 : q11EdgeS005G006082E0LogDown = N3.frac (768984781103) (1099511627776) := by simp only [q11EdgeS005G006082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((768984781103 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-330526846673 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082E0LogDown - (1 : Rat)) = N3.frac (-330526846673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((768984781103 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1868496408879 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082E0LogDown + (1 : Rat)) = N3.frac (1868496408879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-330526846673 : Int) * 1099511627776 * (1868496408879 : Int) = (-330526846673 : Int) * 1099511627776 * (1868496408879 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082E0LogDown - (1 : Rat)) / (q11EdgeS005G006082E0LogDown + (1 : Rat))) = N3.frac (-330526846673) (1868496408879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082E0LogDown = ((q11EdgeS005G006082E0LogDown - (1 : Rat)) / (q11EdgeS005G006082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082E0LogDown = N3.frac (-330526846673) (1868496408879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-330526846673 : Int) * 1868496408879 = (-330526846673 : Int) * 1868496408879 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082E0LogDown = q11EdgeS005G006082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082E0LogH0 : Rat := ((7475017353375174743005354203196035915084477151018261110082298297112501821261188137785258507866937629845844904536565708717156 : Rat) / 7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755)
def q11EdgeS005G006082E0LogH1 : Rat := ((719739688292726004991758095556171031124452432817132109863929495255575129227282120571885446345506769 : Rat) / 2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555)
def q11EdgeS005G006082E0LogH2 : Rat := ((124141678757445185120314550561548433993007428573732763647809958860327505696 : Rat) / 606806983637745524369423451521457662349580624291071715745684973534228194355)
def q11EdgeS005G006082E0LogH3 : Rat := ((5089854500286139290570053671733595379491999033685 : Rat) / 34761301699803631952934625130030252276291721383031)
def q11EdgeS005G006082E0LogH4 : Rat := ((486262951818213361863252 : Rat) / 4267118569992323405600339)
def q11EdgeS005G006082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082E0LogP1 : Rat := ((109247996371596851168929 : Rat) / 3491278829993719150036641)
def q11EdgeS005G006082E0LogP2 : Rat := ((11935124711208438758315721231231169913695007041 : Rat) / 12189027868762312502977076344296322226751642562881)
def q11EdgeS005G006082E0LogP3 : Rat := ((1303888461144655433628249809362860350129534539280796529209011735429089 : Rat) / 42555294956413322488245281015790537359580978846386847597749335806296522721)
def q11EdgeS005G006082E0LogP4 : Rat := ((142447201872098318671251689129277161627485823335961415079351932448074131945887749653039575681 : Rat) / 148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161)
def q11EdgeS005G006082E0LogP5 : Rat := ((15562071393267121303300133194671843620057126477775247966098509149991192080936728132715374157872305838574103011215649 : Rat) / 518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201)
def q11EdgeS005G006082E0LogP6 : Rat := ((1700125119106177622478577774585543730782441741235872888841972011934656772089876058507064056538440699846921402311136939211241497902947369921 : Rat) / 1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841)
theorem q11EdgeS005G006082E0LogH6_exact : hsum (q11EdgeS005G006082E0LogY ^ 2) 6 0 = q11EdgeS005G006082E0LogH6 := by
  have hBridge1 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge8 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082E0LogH5_exact : hsum (q11EdgeS005G006082E0LogY ^ 2) 5 1 = q11EdgeS005G006082E0LogH5 := by
  have hBridge1 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge8 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (109247996371596851168929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3491278829993719150036641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH6)) = q11EdgeS005G006082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 5 0 q11EdgeS005G006082E0LogH6 q11EdgeS005G006082E0LogH5 q11EdgeS005G006082E0LogH6_exact hBridge32
theorem q11EdgeS005G006082E0LogH4_exact : hsum (q11EdgeS005G006082E0LogY ^ 2) 4 2 = q11EdgeS005G006082E0LogH4 := by
  have hBridge1 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge8 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E0LogH4 = N3.frac (486262951818213361863252) (4267118569992323405600339) := by simp only [q11EdgeS005G006082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38404067129930910650403051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (109247996371596851168929 : Int) * (1 : Int) * (38404067129930910650403051 : Int) = (109247996371596851168929 : Int) * 3491278829993719150036641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH5) = N3.frac (109247996371596851168929) (38404067129930910650403051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38404067129930910650403051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4267118569992323405600339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38404067129930910650403051 + (109247996371596851168929 : Int) * 9) * (4267118569992323405600339 : Int) = (486262951818213361863252 : Int) * 9 * 38404067129930910650403051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH5)) = N3.frac (486262951818213361863252) (4267118569992323405600339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4267118569992323405600339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4267118569992323405600339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (486262951818213361863252 : Int) * 4267118569992323405600339 = (486262951818213361863252 : Int) * 4267118569992323405600339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH5)) = q11EdgeS005G006082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 4 1 q11EdgeS005G006082E0LogH5 q11EdgeS005G006082E0LogH4 q11EdgeS005G006082E0LogH5_exact hBridge32
theorem q11EdgeS005G006082E0LogH3_exact : hsum (q11EdgeS005G006082E0LogY ^ 2) 3 3 = q11EdgeS005G006082E0LogH3 := by
  have hBridge1 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge8 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E0LogH3 = N3.frac (5089854500286139290570053671733595379491999033685) (34761301699803631952934625130030252276291721383031) := by simp only [q11EdgeS005G006082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E0LogH4 = N3.frac (486262951818213361863252) (4267118569992323405600339) := by simp only [q11EdgeS005G006082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4267118569992323405600339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4965900242829090278990660732861464610898817340433 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (109247996371596851168929 : Int) * (486262951818213361863252 : Int) * (4965900242829090278990660732861464610898817340433 : Int) = (17707751065292715939913276981732966941883099036 : Int) * 3491278829993719150036641 * 4267118569992323405600339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH4) = N3.frac (17707751065292715939913276981732966941883099036) (4965900242829090278990660732861464610898817340433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4965900242829090278990660732861464610898817340433 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34761301699803631952934625130030252276291721383031 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4965900242829090278990660732861464610898817340433 + (17707751065292715939913276981732966941883099036 : Int) * 7) * (34761301699803631952934625130030252276291721383031 : Int) = (5089854500286139290570053671733595379491999033685 : Int) * 7 * 4965900242829090278990660732861464610898817340433 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH4)) = N3.frac (5089854500286139290570053671733595379491999033685) (34761301699803631952934625130030252276291721383031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34761301699803631952934625130030252276291721383031 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34761301699803631952934625130030252276291721383031 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5089854500286139290570053671733595379491999033685 : Int) * 34761301699803631952934625130030252276291721383031 = (5089854500286139290570053671733595379491999033685 : Int) * 34761301699803631952934625130030252276291721383031 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH4)) = q11EdgeS005G006082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 3 2 q11EdgeS005G006082E0LogH4 q11EdgeS005G006082E0LogH3 q11EdgeS005G006082E0LogH4_exact hBridge32
theorem q11EdgeS005G006082E0LogH2_exact : hsum (q11EdgeS005G006082E0LogY ^ 2) 2 4 = q11EdgeS005G006082E0LogH2 := by
  have hBridge1 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge8 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E0LogH2 = N3.frac (124141678757445185120314550561548433993007428573732763647809958860327505696) (606806983637745524369423451521457662349580624291071715745684973534228194355) := by simp only [q11EdgeS005G006082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E0LogH3 = N3.frac (5089854500286139290570053671733595379491999033685) (34761301699803631952934625130030252276291721383031) := by simp only [q11EdgeS005G006082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34761301699803631952934625130030252276291721383031 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (121361396727549104873884690304291532469916124858214343149136994706845638871 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (109247996371596851168929 : Int) * (5089854500286139290570053671733595379491999033685 : Int) * (121361396727549104873884690304291532469916124858214343149136994706845638871 : Int) = (556056405979216049285972051451380304618260743103684099734592830696373365 : Int) * 3491278829993719150036641 * 34761301699803631952934625130030252276291721383031 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH3) = N3.frac (556056405979216049285972051451380304618260743103684099734592830696373365) (121361396727549104873884690304291532469916124858214343149136994706845638871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (121361396727549104873884690304291532469916124858214343149136994706845638871 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (606806983637745524369423451521457662349580624291071715745684973534228194355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 121361396727549104873884690304291532469916124858214343149136994706845638871 + (556056405979216049285972051451380304618260743103684099734592830696373365 : Int) * 5) * (606806983637745524369423451521457662349580624291071715745684973534228194355 : Int) = (124141678757445185120314550561548433993007428573732763647809958860327505696 : Int) * 5 * 121361396727549104873884690304291532469916124858214343149136994706845638871 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH3)) = N3.frac (124141678757445185120314550561548433993007428573732763647809958860327505696) (606806983637745524369423451521457662349580624291071715745684973534228194355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (606806983637745524369423451521457662349580624291071715745684973534228194355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (606806983637745524369423451521457662349580624291071715745684973534228194355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (124141678757445185120314550561548433993007428573732763647809958860327505696 : Int) * 606806983637745524369423451521457662349580624291071715745684973534228194355 = (124141678757445185120314550561548433993007428573732763647809958860327505696 : Int) * 606806983637745524369423451521457662349580624291071715745684973534228194355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH3)) = q11EdgeS005G006082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 2 3 q11EdgeS005G006082E0LogH3 q11EdgeS005G006082E0LogH2 q11EdgeS005G006082E0LogH3_exact hBridge32
theorem q11EdgeS005G006082E0LogH1_exact : hsum (q11EdgeS005G006082E0LogY ^ 2) 1 5 = q11EdgeS005G006082E0LogH1 := by
  have hBridge1 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge8 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E0LogH1 = N3.frac (719739688292726004991758095556171031124452432817132109863929495255575129227282120571885446345506769) (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555) := by simp only [q11EdgeS005G006082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E0LogH2 = N3.frac (124141678757445185120314550561548433993007428573732763647809958860327505696) (606806983637745524369423451521457662349580624291071715745684973534228194355) := by simp only [q11EdgeS005G006082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (606806983637745524369423451521457662349580624291071715745684973534228194355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (109247996371596851168929 : Int) * (124141678757445185120314550561548433993007428573732763647809958860327505696 : Int) * (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 : Int) = (13562229670457313479334736785127241866015636052388174551676155982918779690164723701634428505719584 : Int) * 3491278829993719150036641 * 606806983637745524369423451521457662349580624291071715745684973534228194355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH2) = N3.frac (13562229670457313479334736785127241866015636052388174551676155982918779690164723701634428505719584) (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 + (13562229670457313479334736785127241866015636052388174551676155982918779690164723701634428505719584 : Int) * 3) * (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 : Int) = (719739688292726004991758095556171031124452432817132109863929495255575129227282120571885446345506769 : Int) * 3 * 2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH2)) = N3.frac (719739688292726004991758095556171031124452432817132109863929495255575129227282120571885446345506769) (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (719739688292726004991758095556171031124452432817132109863929495255575129227282120571885446345506769 : Int) * 2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 = (719739688292726004991758095556171031124452432817132109863929495255575129227282120571885446345506769 : Int) * 2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH2)) = q11EdgeS005G006082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 1 4 q11EdgeS005G006082E0LogH2 q11EdgeS005G006082E0LogH1 q11EdgeS005G006082E0LogH2_exact hBridge32
theorem q11EdgeS005G006082E0LogH0_exact : hsum (q11EdgeS005G006082E0LogY ^ 2) 0 6 = q11EdgeS005G006082E0LogH0 := by
  have hBridge1 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge8 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082E0LogH0 = N3.frac (7475017353375174743005354203196035915084477151018261110082298297112501821261188137785258507866937629845844904536565708717156) (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755) := by simp only [q11EdgeS005G006082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082E0LogH1 = N3.frac (719739688292726004991758095556171031124452432817132109863929495255575129227282120571885446345506769) (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555) := by simp only [q11EdgeS005G006082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (109247996371596851168929 : Int) * (719739688292726004991758095556171031124452432817132109863929495255575129227282120571885446345506769 : Int) * (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 : Int) = (78630118855097979253319023920637691143283006990074246720844105941750639805716504117914009253162630458492733925284531980401 : Int) * 3491278829993719150036641 * 2118532375866806074537270076313131367775310390294231805936760017817969048611352190610753053519361555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH1) = N3.frac (78630118855097979253319023920637691143283006990074246720844105941750639805716504117914009253162630458492733925284531980401) (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 + (78630118855097979253319023920637691143283006990074246720844105941750639805716504117914009253162630458492733925284531980401 : Int) * 1) * (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 : Int) = (7475017353375174743005354203196035915084477151018261110082298297112501821261188137785258507866937629845844904536565708717156 : Int) * 1 * 7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH1)) = N3.frac (7475017353375174743005354203196035915084477151018261110082298297112501821261188137785258507866937629845844904536565708717156) (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7475017353375174743005354203196035915084477151018261110082298297112501821261188137785258507866937629845844904536565708717156 : Int) * 7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 = (7475017353375174743005354203196035915084477151018261110082298297112501821261188137785258507866937629845844904536565708717156 : Int) * 7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082E0LogY ^ 2) * q11EdgeS005G006082E0LogH1)) = q11EdgeS005G006082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 0 5 q11EdgeS005G006082E0LogH1 q11EdgeS005G006082E0LogH0 q11EdgeS005G006082E0LogH1_exact hBridge32
theorem q11EdgeS005G006082E0LogP0_exact : (q11EdgeS005G006082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082E0LogP0 := by
  have hBridge1 : q11EdgeS005G006082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082E0LogP1_exact : (q11EdgeS005G006082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082E0LogP1 := by
  have hBridge1 : q11EdgeS005G006082E0LogP1 = N3.frac (109247996371596851168929) (3491278829993719150036641) := by simp only [q11EdgeS005G006082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge10 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (109247996371596851168929 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1 * 3491278829993719150036641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E0LogP0 * (q11EdgeS005G006082E0LogY ^ 2)) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (109247996371596851168929 : Int) * 3491278829993719150036641 = (109247996371596851168929 : Int) * 3491278829993719150036641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E0LogP0 * (q11EdgeS005G006082E0LogY ^ 2)) = q11EdgeS005G006082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 0 q11EdgeS005G006082E0LogP0 q11EdgeS005G006082E0LogP1 q11EdgeS005G006082E0LogP0_exact hBridge19
theorem q11EdgeS005G006082E0LogP2_exact : (q11EdgeS005G006082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082E0LogP2 := by
  have hBridge1 : q11EdgeS005G006082E0LogP2 = N3.frac (11935124711208438758315721231231169913695007041) (12189027868762312502977076344296322226751642562881) := by simp only [q11EdgeS005G006082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E0LogP1 = N3.frac (109247996371596851168929) (3491278829993719150036641) := by simp only [q11EdgeS005G006082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge10 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge9.trans hBridge8
  have hInt11 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12189027868762312502977076344296322226751642562881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (109247996371596851168929 : Int) * (109247996371596851168929 : Int) * (12189027868762312502977076344296322226751642562881 : Int) = (11935124711208438758315721231231169913695007041 : Int) * 3491278829993719150036641 * 3491278829993719150036641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E0LogP1 * (q11EdgeS005G006082E0LogY ^ 2)) = N3.frac (11935124711208438758315721231231169913695007041) (12189027868762312502977076344296322226751642562881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12189027868762312502977076344296322226751642562881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12189027868762312502977076344296322226751642562881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11935124711208438758315721231231169913695007041 : Int) * 12189027868762312502977076344296322226751642562881 = (11935124711208438758315721231231169913695007041 : Int) * 12189027868762312502977076344296322226751642562881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E0LogP1 * (q11EdgeS005G006082E0LogY ^ 2)) = q11EdgeS005G006082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 1 q11EdgeS005G006082E0LogP1 q11EdgeS005G006082E0LogP2 q11EdgeS005G006082E0LogP1_exact hBridge19
theorem q11EdgeS005G006082E0LogP3_exact : (q11EdgeS005G006082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082E0LogP3 := by
  have hBridge1 : q11EdgeS005G006082E0LogP3 = N3.frac (1303888461144655433628249809362860350129534539280796529209011735429089) (42555294956413322488245281015790537359580978846386847597749335806296522721) := by simp only [q11EdgeS005G006082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E0LogP2 = N3.frac (11935124711208438758315721231231169913695007041) (12189027868762312502977076344296322226751642562881) := by simp only [q11EdgeS005G006082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge10 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge9.trans hBridge8
  have hInt11 : (12189027868762312502977076344296322226751642562881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42555294956413322488245281015790537359580978846386847597749335806296522721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11935124711208438758315721231231169913695007041 : Int) * (109247996371596851168929 : Int) * (42555294956413322488245281015790537359580978846386847597749335806296522721 : Int) = (1303888461144655433628249809362860350129534539280796529209011735429089 : Int) * 12189027868762312502977076344296322226751642562881 * 3491278829993719150036641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E0LogP2 * (q11EdgeS005G006082E0LogY ^ 2)) = N3.frac (1303888461144655433628249809362860350129534539280796529209011735429089) (42555294956413322488245281015790537359580978846386847597749335806296522721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42555294956413322488245281015790537359580978846386847597749335806296522721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42555294956413322488245281015790537359580978846386847597749335806296522721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1303888461144655433628249809362860350129534539280796529209011735429089 : Int) * 42555294956413322488245281015790537359580978846386847597749335806296522721 = (1303888461144655433628249809362860350129534539280796529209011735429089 : Int) * 42555294956413322488245281015790537359580978846386847597749335806296522721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E0LogP2 * (q11EdgeS005G006082E0LogY ^ 2)) = q11EdgeS005G006082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 2 q11EdgeS005G006082E0LogP2 q11EdgeS005G006082E0LogP3 q11EdgeS005G006082E0LogP2_exact hBridge19
theorem q11EdgeS005G006082E0LogP4_exact : (q11EdgeS005G006082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082E0LogP4 := by
  have hBridge1 : q11EdgeS005G006082E0LogP4 = N3.frac (142447201872098318671251689129277161627485823335961415079351932448074131945887749653039575681) (148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161) := by simp only [q11EdgeS005G006082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E0LogP3 = N3.frac (1303888461144655433628249809362860350129534539280796529209011735429089) (42555294956413322488245281015790537359580978846386847597749335806296522721) := by simp only [q11EdgeS005G006082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge10 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge9.trans hBridge8
  have hInt11 : (42555294956413322488245281015790537359580978846386847597749335806296522721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1303888461144655433628249809362860350129534539280796529209011735429089 : Int) * (109247996371596851168929 : Int) * (148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161 : Int) = (142447201872098318671251689129277161627485823335961415079351932448074131945887749653039575681 : Int) * 42555294956413322488245281015790537359580978846386847597749335806296522721 * 3491278829993719150036641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E0LogP3 * (q11EdgeS005G006082E0LogY ^ 2)) = N3.frac (142447201872098318671251689129277161627485823335961415079351932448074131945887749653039575681) (148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (142447201872098318671251689129277161627485823335961415079351932448074131945887749653039575681 : Int) * 148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161 = (142447201872098318671251689129277161627485823335961415079351932448074131945887749653039575681 : Int) * 148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E0LogP3 * (q11EdgeS005G006082E0LogY ^ 2)) = q11EdgeS005G006082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 3 q11EdgeS005G006082E0LogP3 q11EdgeS005G006082E0LogP4 q11EdgeS005G006082E0LogP3_exact hBridge19
theorem q11EdgeS005G006082E0LogP5_exact : (q11EdgeS005G006082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082E0LogP5 := by
  have hBridge1 : q11EdgeS005G006082E0LogP5 = N3.frac (15562071393267121303300133194671843620057126477775247966098509149991192080936728132715374157872305838574103011215649) (518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201) := by simp only [q11EdgeS005G006082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E0LogP4 = N3.frac (142447201872098318671251689129277161627485823335961415079351932448074131945887749653039575681) (148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161) := by simp only [q11EdgeS005G006082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge10 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge9.trans hBridge8
  have hInt11 : (148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (142447201872098318671251689129277161627485823335961415079351932448074131945887749653039575681 : Int) * (109247996371596851168929 : Int) * (518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201 : Int) = (15562071393267121303300133194671843620057126477775247966098509149991192080936728132715374157872305838574103011215649 : Int) * 148572400385464322110405953403778043973852936462192879896863689561260167045471452328546318039020161 * 3491278829993719150036641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E0LogP4 * (q11EdgeS005G006082E0LogY ^ 2)) = N3.frac (15562071393267121303300133194671843620057126477775247966098509149991192080936728132715374157872305838574103011215649) (518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15562071393267121303300133194671843620057126477775247966098509149991192080936728132715374157872305838574103011215649 : Int) * 518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201 = (15562071393267121303300133194671843620057126477775247966098509149991192080936728132715374157872305838574103011215649 : Int) * 518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E0LogP4 * (q11EdgeS005G006082E0LogY ^ 2)) = q11EdgeS005G006082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 4 q11EdgeS005G006082E0LogP4 q11EdgeS005G006082E0LogP5 q11EdgeS005G006082E0LogP4_exact hBridge19
theorem q11EdgeS005G006082E0LogP6_exact : (q11EdgeS005G006082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082E0LogP6 := by
  have hBridge1 : q11EdgeS005G006082E0LogP6 = N3.frac (1700125119106177622478577774585543730782441741235872888841972011934656772089876058507064056538440699846921402311136939211241497902947369921) (1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841) := by simp only [q11EdgeS005G006082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082E0LogP5 = N3.frac (15562071393267121303300133194671843620057126477775247966098509149991192080936728132715374157872305838574103011215649) (518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201) := by simp only [q11EdgeS005G006082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge10 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge9.trans hBridge8
  have hInt11 : (518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15562071393267121303300133194671843620057126477775247966098509149991192080936728132715374157872305838574103011215649 : Int) * (109247996371596851168929 : Int) * (1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841 : Int) = (1700125119106177622478577774585543730782441741235872888841972011934656772089876058507064056538440699846921402311136939211241497902947369921 : Int) * 518707676187122266548844025559573381938733095814963754053920164056130602335838270413034549253433571385606515861050887719201 * 3491278829993719150036641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082E0LogP5 * (q11EdgeS005G006082E0LogY ^ 2)) = N3.frac (1700125119106177622478577774585543730782441741235872888841972011934656772089876058507064056538440699846921402311136939211241497902947369921) (1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1700125119106177622478577774585543730782441741235872888841972011934656772089876058507064056538440699846921402311136939211241497902947369921 : Int) * 1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841 = (1700125119106177622478577774585543730782441741235872888841972011934656772089876058507064056538440699846921402311136939211241497902947369921 : Int) * 1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082E0LogP5 * (q11EdgeS005G006082E0LogY ^ 2)) = q11EdgeS005G006082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0LogY ^ 2) 5 q11EdgeS005G006082E0LogP5 q11EdgeS005G006082E0LogP6 q11EdgeS005G006082E0LogP5_exact hBridge19
def q11EdgeS005G006082E0LogPositive : QI := ⟨((1131116159503 : Rat) / 1099511627776), ((282779040065 : Rat) / 274877906944)⟩
theorem q11EdgeS005G006082E0LogPositive_exact : logPos q11EdgeS005G006082E0LogArgument q11EdgeS005G006082E0LogK = q11EdgeS005G006082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082E0LogArgument q11EdgeS005G006082E0LogK q11EdgeS005G006082E0LogDown q11EdgeS005G006082E0LogUp q11EdgeS005G006082E0LogY q11EdgeS005G006082E0LogH0 q11EdgeS005G006082E0LogP6 q11EdgeS005G006082E0LogPositive
    q11EdgeS005G006082E0LogDown_exact q11EdgeS005G006082E0LogUp_exact q11EdgeS005G006082E0LogY_exact q11EdgeS005G006082E0LogH0_exact q11EdgeS005G006082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E0LogDown = N3.frac (768984781103) (1099511627776) := by simp only [q11EdgeS005G006082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082E0LogUp = N3.frac (48061548819) (68719476736) := by simp only [q11EdgeS005G006082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082E0LogY = N3.frac (-330526846673) (1868496408879) := by simp only [q11EdgeS005G006082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082E0LogH0 = N3.frac (7475017353375174743005354203196035915084477151018261110082298297112501821261188137785258507866937629845844904536565708717156) (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755) := by simp only [q11EdgeS005G006082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082E0LogP6 = N3.frac (1700125119106177622478577774585543730782441741235872888841972011934656772089876058507064056538440699846921402311136939211241497902947369921) (1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841) := by simp only [q11EdgeS005G006082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (768984781103 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1868496408879 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-330526846673 : Int) * 1 < (0 : Int) * 1868496408879 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G006082E0LogY) = N3.frac (330526846673) (1868496408879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-330526846673) (1868496408879))
  have hInt18 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-330526846673 : Int) * (7475017353375174743005354203196035915084477151018261110082298297112501821261188137785258507866937629845844904536565708717156 : Int) * (13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 : Int) = (-2470693914637050641325912887937832249466528227136984655755250583661152888107429983103554536629404058266111607387895776127145000736621988 : Int) * 1868496408879 * 7396387234520076763752035179275398223941194144028186863361454191170751181455471633667344498613774999387352170611281176736755 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0) = N3.frac (-2470693914637050641325912887937832249466528227136984655755250583661152888107429983103554536629404058266111607387895776127145000736621988) (13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2470693914637050641325912887937832249466528227136984655755250583661152888107429983103554536629404058266111607387895776127145000736621988 : Int) * (13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 : Int) = (-4941387829274101282651825775875664498933056454273969311510501167322305776214859966207109073258808116532223214775791552254290001473243976 : Int) * 1 * 13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) = N3.frac (-4941387829274101282651825775875664498933056454273969311510501167322305776214859966207109073258808116532223214775791552254290001473243976) (13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3383759417862068541013782756161414732583145755768284696320176569689542601118358088843997545213576630410337969004316322126425727063180337116500867793149488464239 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (330526846673 : Int) * (1700125119106177622478577774585543730782441741235872888841972011934656772089876058507064056538440699846921402311136939211241497902947369921 : Int) * (3383759417862068541013782756161414732583145755768284696320176569689542601118358088843997545213576630410337969004316322126425727063180337116500867793149488464239 : Int) = (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833 : Int) * 1868496408879 * 1810953128827337162734622388483436492164883561903722988268545851548402226100138444634342509466568674607387366208103958650747562694363621976069243841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) = N3.frac (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833) (3383759417862068541013782756161414732583145755768284696320176569689542601118358088843997545213576630410337969004316322126425727063180337116500867793149488464239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1868496408879 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-330526846673 : Int) * (-330526846673 : Int) * (3491278829993719150036641 : Int) = (109247996371596851168929 : Int) * 1868496408879 * 1868496408879 := by decide +kernel
  have hBridge37 : (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) = N3.frac (109247996371596851168929) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G006082E0LogY ^ 2) = (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogY) := pow_two q11EdgeS005G006082E0LogY
  have hBridge39 : (q11EdgeS005G006082E0LogY ^ 2) = N3.frac (109247996371596851168929) (3491278829993719150036641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3491278829993719150036641 - (109247996371596851168929 : Int) * 1) * (3491278829993719150036641 : Int) = (3382030833622122298867712 : Int) * 1 * 3491278829993719150036641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2)) = N3.frac (3382030833622122298867712) (3491278829993719150036641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3383759417862068541013782756161414732583145755768284696320176569689542601118358088843997545213576630410337969004316322126425727063180337116500867793149488464239 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3491278829993719150036641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3277875885034752947920798184088879635203035848848258965773106569750512741486597588698062617276810339700045609662176618728405163172000350828883316593818177896448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3382030833622122298867712 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833 : Int) * 3491278829993719150036641 * (3277875885034752947920798184088879635203035848848258965773106569750512741486597588698062617276810339700045609662176618728405163172000350828883316593818177896448 : Int) = (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833 : Int) * 3383759417862068541013782756161414732583145755768284696320176569689542601118358088843997545213576630410337969004316322126425727063180337116500867793149488464239 * (3382030833622122298867712 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))) = N3.frac (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833) (3277875885034752947920798184088879635203035848848258965773106569750512741486597588698062617276810339700045609662176618728405163172000350828883316593818177896448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3277875885034752947920798184088879635203035848848258965773106569750512741486597588698062617276810339700045609662176618728405163172000350828883316593818177896448 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1638937942517376473960399092044439817601517924424129482886553284875256370743298794349031308638405169850022804831088309364202581586000175414441658296909088948224 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833 : Int) * (1638937942517376473960399092044439817601517924424129482886553284875256370743298794349031308638405169850022804831088309364202581586000175414441658296909088948224 : Int) = (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833 : Int) * 1 * 3277875885034752947920798184088879635203035848848258965773106569750512741486597588698062617276810339700045609662176618728405163172000350828883316593818177896448 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2)))) = N3.frac (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833) (1638937942517376473960399092044439817601517924424129482886553284875256370743298794349031308638405169850022804831088309364202581586000175414441658296909088948224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G006082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G006082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G006082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G006082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((48061548819 : Int) * 1099511627776 - (768984781103 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G006082E0LogUp - q11EdgeS005G006082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (768984781103 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (768984781103 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (768984781103 : Int) = (1 : Int) * 1099511627776 * (768984781103 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082E0LogUp - q11EdgeS005G006082E0LogDown) / q11EdgeS005G006082E0LogDown) = N3.frac (1) (768984781103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1638937942517376473960399092044439817601517924424129482886553284875256370743298794349031308638405169850022804831088309364202581586000175414441658296909088948224 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-4941387829274101282651825775875664498933056454273969311510501167322305776214859966207109073258808116532223214775791552254290001473243976 : Int) * 1638937942517376473960399092044439817601517924424129482886553284875256370743298794349031308638405169850022804831088309364202581586000175414441658296909088948224 - (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833 : Int) * 13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645) * (8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120 : Int) = (-2930013002720286588166104286721497266590913190629430134789324252909038836828313090574067141073001941334996428430789515951217408023105768886840898641240511019221 : Int) * 13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 * 1638937942517376473960399092044439817601517924424129482886553284875256370743298794349031308638405169850022804831088309364202581586000175414441658296909088948224 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))))) = N3.frac (-2930013002720286588166104286721497266590913190629430134789324252909038836828313090574067141073001941334996428430789515951217408023105768886840898641240511019221) (8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G006082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (781506510981262433033179803869457157898673021518769017642285005986812768336915394949451116866304955410968210616630701715565958779335105616780118130163712000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-2930013002720286588166104286721497266590913190629430134789324252909038836828313090574067141073001941334996428430789515951217408023105768886840898641240511019221 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120) * (781506510981262433033179803869457157898673021518769017642285005986812768336915394949451116866304955410968210616630701715565958779335105616780118130163712000000000000000000000 : Int) = (803970254608734663434541095031591682997460280182278116740494774700069434054426125436860258949443222289292235433925385768215958958182530659660846401937386688485981630471098683 : Int) * 8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))))) + ((q11EdgeS005G006082E0LogK : Rat) * L2.lo)) = N3.frac (803970254608734663434541095031591682997460280182278116740494774700069434054426125436860258949443222289292235433925385768215958958182530659660846401937386688485981630471098683) (781506510981262433033179803869457157898673021518769017642285005986812768336915394949451116866304955410968210616630701715565958779335105616780118130163712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1638937942517376473960399092044439817601517924424129482886553284875256370743298794349031308638405169850022804831088309364202581586000175414441658296909088948224 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-4941387829274101282651825775875664498933056454273969311510501167322305776214859966207109073258808116532223214775791552254290001473243976 : Int) * 1638937942517376473960399092044439817601517924424129482886553284875256370743298794349031308638405169850022804831088309364202581586000175414441658296909088948224 + (561936994567723433832080554327541568826664511726024499857588055715683625003431569765737938702870592328806204912775306946980540135342336372666979122833 : Int) * 13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645) * (8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120 : Int) = (-2930012997100916642488869948400691723315497502362785017529079254333158279671476840539751443415622554306290505142727466823464338553300367533417534914570719790891 : Int) * 13820122986379241416098089810503756546786775900191611457544440214753812131250395247952684628551995379956977955879664600977956033427647645 * 1638937942517376473960399092044439817601517924424129482886553284875256370743298794349031308638405169850022804831088309364202581586000175414441658296909088948224 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))))) = N3.frac (-2930012997100916642488869948400691723315497502362785017529079254333158279671476840539751443415622554306290505142727466823464338553300367533417534914570719790891) (8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (768984781103 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (744971792053352942709272314565654462546144511101877037675706038579661986701499451976832413017456895386374002195949231529182991630000079733837117407685949521920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2930012997100916642488869948400691723315497502362785017529079254333158279671476840539751443415622554306290505142727466823464338553300367533417534914570719790891 : Int) * 768984781103 + (1 : Int) * 8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120) * (744971792053352942709272314565654462546144511101877037675706038579661986701499451976832413017456895386374002195949231529182991630000079733837117407685949521920 : Int) = (-266364817917296376188806133306418273964769328861623551047731912440092072831616354257655384391720974953466914361537510283119631777204988914101004674562707417441 : Int) * 8194689712586882369801995460222199088007589622120647414432766424376281853716493971745156543192025849250114024155441546821012907930000877072208291484545444741120 * 768984781103 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))))) + ((q11EdgeS005G006082E0LogUp - q11EdgeS005G006082E0LogDown) / q11EdgeS005G006082E0LogDown)) = N3.frac (-266364817917296376188806133306418273964769328861623551047731912440092072831616354257655384391720974953466914361537510283119631777204988914101004674562707417441) (744971792053352942709272314565654462546144511101877037675706038579661986701499451976832413017456895386374002195949231529182991630000079733837117407685949521920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G006082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (744971792053352942709272314565654462546144511101877037675706038579661986701499451976832413017456895386374002195949231529182991630000079733837117407685949521920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (71046046452842039366652709442677923445333911047160819785662273271528433485174126813586465169664086855542564601511881974142359889030464146980010739105792000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-266364817917296376188806133306418273964769328861623551047731912440092072831616354257655384391720974953466914361537510283119631777204988914101004674562707417441 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 744971792053352942709272314565654462546144511101877037675706038579661986701499451976832413017456895386374002195949231529182991630000079733837117407685949521920) * (71046046452842039366652709442677923445333911047160819785662273271528433485174126813586465169664086855542564601511881974142359889030464146980010739105792000000000000000000000 : Int) = (73088205013241438731809094449949549099536407397843621486603987295595233217932423813988272106458646317763932264188405883167699123100920821235112188551553405624503944782757487 : Int) * 744971792053352942709272314565654462546144511101877037675706038579661986701499451976832413017456895386374002195949231529182991630000079733837117407685949521920 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))))) + ((q11EdgeS005G006082E0LogUp - q11EdgeS005G006082E0LogDown) / q11EdgeS005G006082E0LogDown)) + ((q11EdgeS005G006082E0LogK : Rat) * L2.hi)) = N3.frac (73088205013241438731809094449949549099536407397843621486603987295595233217932423813988272106458646317763932264188405883167699123100920821235112188551553405624503944782757487) (71046046452842039366652709442677923445333911047160819785662273271528433485174126813586465169664086855542564601511881974142359889030464146980010739105792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (781506510981262433033179803869457157898673021518769017642285005986812768336915394949451116866304955410968210616630701715565958779335105616780118130163712000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1131116159503 : Int) * 781506510981262433033179803869457157898673021518769017642285005986812768336915394949451116866304955410968210616630701715565958779335105616780118130163712000000000000000000000 ≤ (803970254608734663434541095031591682997460280182278116740494774700069434054426125436860258949443222289292235433925385768215958958182530659660846401937386688485981630471098683 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (803970254608734663434541095031591682997460280182278116740494774700069434054426125436860258949443222289292235433925385768215958958182530659660846401937386688485981630471098683 : Int) * 1099511627776 < ((1131116159503 : Int)+1) * 781506510981262433033179803869457157898673021518769017642285005986812768336915394949451116866304955410968210616630701715565958779335105616780118130163712000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))))) + ((q11EdgeS005G006082E0LogK : Rat) * L2.lo))) = N3.frac (1131116159503) 1099511627776 := root129_rdn_cert (1131116159503 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71046046452842039366652709442677923445333911047160819785662273271528433485174126813586465169664086855542564601511881974142359889030464146980010739105792000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1131116160260 : Int)-1) * 71046046452842039366652709442677923445333911047160819785662273271528433485174126813586465169664086855542564601511881974142359889030464146980010739105792000000000000000000000 < (73088205013241438731809094449949549099536407397843621486603987295595233217932423813988272106458646317763932264188405883167699123100920821235112188551553405624503944782757487 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (73088205013241438731809094449949549099536407397843621486603987295595233217932423813988272106458646317763932264188405883167699123100920821235112188551553405624503944782757487 : Int) * 1099511627776 ≤ (1131116160260 : Int) * 71046046452842039366652709442677923445333911047160819785662273271528433485174126813586465169664086855542564601511881974142359889030464146980010739105792000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))))) + ((q11EdgeS005G006082E0LogUp - q11EdgeS005G006082E0LogDown) / q11EdgeS005G006082E0LogDown)) + ((q11EdgeS005G006082E0LogK : Rat) * L2.hi))) = N3.frac (1131116160260) 1099511627776 := root129_rup_cert (1131116160260 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G006082E0LogPositive.lo = N3.frac (1131116159503) (1099511627776) := by simp only [q11EdgeS005G006082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G006082E0LogPositive.hi = N3.frac (282779040065) (274877906944) := by simp only [q11EdgeS005G006082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1131116159503 : Int) * 1099511627776 = (1131116159503 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))))) + ((q11EdgeS005G006082E0LogK : Rat) * L2.lo))) = q11EdgeS005G006082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1131116160260 : Int) * 274877906944 = (282779040065 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G006082E0LogY * q11EdgeS005G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082E0LogY) * q11EdgeS005G006082E0LogP6) / ((1 : Rat) - (q11EdgeS005G006082E0LogY ^ 2))))) + ((q11EdgeS005G006082E0LogUp - q11EdgeS005G006082E0LogDown) / q11EdgeS005G006082E0LogDown)) + ((q11EdgeS005G006082E0LogK : Rat) * L2.hi))) = q11EdgeS005G006082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G006082E0LogValue : QI := ⟨((1131116159503 : Rat) / 1099511627776), ((282779040065 : Rat) / 274877906944)⟩
theorem q11EdgeS005G006082E0LogValue_exact : logI q11EdgeS005G006082E0LogArgument = q11EdgeS005G006082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082E0LogArgument q11EdgeS005G006082E0LogK q11EdgeS005G006082E0LogPositive q11EdgeS005G006082E0LogValue q11EdgeS005G006082E0LogK_exact q11EdgeS005G006082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E0LogArgument = N3.frac (242728948014048999182947315277607073562525441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (242728948014048999182947315277607073562525441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082E0LogPositive.lo = N3.frac (1131116159503) (1099511627776) := by simp only [q11EdgeS005G006082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082E0LogPositive.hi = N3.frac (282779040065) (274877906944) := by simp only [q11EdgeS005G006082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082E0LogValue.lo = N3.frac (1131116159503) (1099511627776) := by simp only [q11EdgeS005G006082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082E0LogValue.hi = N3.frac (282779040065) (274877906944) := by simp only [q11EdgeS005G006082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1131116159503 : Int) * 1099511627776 = (1131116159503 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082E0LogPositive.lo = q11EdgeS005G006082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (282779040065 : Int) * 274877906944 = (282779040065 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082E0LogPositive.hi = q11EdgeS005G006082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082E0AtanMagnitude : Rat := ((11383922524483295387521 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082E0AtanReduced : Rat := ((10636505815850000000000 : Rat) / 11383922524483295387521)
def q11EdgeS005G006082E0AtanRatio : Rat := ((8394255689950113837437 : Rat) / 77445207545483181550084)
def q11EdgeS005G006082E0AtanDown : Rat := ((119175634363 : Rat) / 1099511627776)
def q11EdgeS005G006082E0AtanUp : Rat := ((29793908591 : Rat) / 274877906944)
def q11EdgeS005G006082E0AtanIndex : Nat := 3
theorem q11EdgeS005G006082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082E0AtanArgument = q11EdgeS005G006082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082E0AtanArgument = N3.frac (11383922524483295387521) (10636505815850000000000) := by simp only [q11EdgeS005G006082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (11383922524483295387521 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082E0AtanMagnitude = N3.frac (11383922524483295387521) (10636505815850000000000) := by simp only [q11EdgeS005G006082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11383922524483295387521 : Int) * 10636505815850000000000 = (11383922524483295387521 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082E0AtanArgument = q11EdgeS005G006082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082E0AtanMagnitude = q11EdgeS005G006082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G006082E0AtanMagnitude = N3.frac (11383922524483295387521) (10636505815850000000000) := by simp only [q11EdgeS005G006082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 10636505815850000000000 < (11383922524483295387521 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 10636505815850000000000 * (11383922524483295387521 : Int) = (10636505815850000000000 : Int) * 1 * (11383922524483295387521 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G006082E0AtanMagnitude) = N3.frac (10636505815850000000000) (11383922524483295387521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G006082E0AtanReduced = N3.frac (10636505815850000000000) (11383922524483295387521) := by simp only [q11EdgeS005G006082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (10636505815850000000000 : Int) * 11383922524483295387521 = (10636505815850000000000 : Int) * 11383922524483295387521 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G006082E0AtanMagnitude) = q11EdgeS005G006082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G006082E0AtanIndex_exact : atIdx q11EdgeS005G006082E0AtanReduced = q11EdgeS005G006082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G006082E0AtanReduced = N3.frac (10636505815850000000000) (11383922524483295387521) := by simp only [q11EdgeS005G006082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (11383922524483295387521 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 11383922524483295387521 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (11383922524483295387521 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 11383922524483295387521 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (11383922524483295387521 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 11383922524483295387521 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G006082E0AtanIndex]
theorem q11EdgeS005G006082E0AtanRatio_exact : (q11EdgeS005G006082E0AtanReduced - (q11EdgeS005G006082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082E0AtanReduced * ((q11EdgeS005G006082E0AtanIndex : Rat) / 4)) = q11EdgeS005G006082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G006082E0AtanReduced = N3.frac (10636505815850000000000) (11383922524483295387521) := by simp only [q11EdgeS005G006082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G006082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G006082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G006082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45535690097933181550084 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10636505815850000000000 : Int) * 4 - (3 : Int) * 11383922524483295387521) * (45535690097933181550084 : Int) = (8394255689950113837437 : Int) * 11383922524483295387521 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082E0AtanReduced - ((q11EdgeS005G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (8394255689950113837437) (45535690097933181550084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10636505815850000000000 : Int) * (3 : Int) * (11383922524483295387521 : Int) = (7977379361887500000000 : Int) * 11383922524483295387521 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082E0AtanReduced * ((q11EdgeS005G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (7977379361887500000000) (11383922524483295387521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11383922524483295387521 + (7977379361887500000000 : Int) * 1) * (11383922524483295387521 : Int) = (19361301886370795387521 : Int) * 1 * 11383922524483295387521 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082E0AtanReduced * ((q11EdgeS005G006082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19361301886370795387521) (11383922524483295387521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45535690097933181550084 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11383922524483295387521 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (77445207545483181550084 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19361301886370795387521 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (8394255689950113837437 : Int) * 11383922524483295387521 * (77445207545483181550084 : Int) = (8394255689950113837437 : Int) * 45535690097933181550084 * (19361301886370795387521 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082E0AtanReduced - ((q11EdgeS005G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082E0AtanReduced * ((q11EdgeS005G006082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8394255689950113837437) (77445207545483181550084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082E0AtanRatio = N3.frac (8394255689950113837437) (77445207545483181550084) := by simp only [q11EdgeS005G006082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (77445207545483181550084 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (77445207545483181550084 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (8394255689950113837437 : Int) * 77445207545483181550084 = (8394255689950113837437 : Int) * 77445207545483181550084 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082E0AtanReduced - ((q11EdgeS005G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082E0AtanReduced * ((q11EdgeS005G006082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082E0AtanDown_exact : rdn q11EdgeS005G006082E0AtanRatio = q11EdgeS005G006082E0AtanDown := by
  have hBridge1 : q11EdgeS005G006082E0AtanRatio = N3.frac (8394255689950113837437) (77445207545483181550084) := by simp only [q11EdgeS005G006082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (77445207545483181550084 : Nat) := by decide +kernel
  have hInt3 : (119175634363 : Int) * 77445207545483181550084 ≤ (8394255689950113837437 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8394255689950113837437 : Int) * 1099511627776 < ((119175634363 : Int)+1) * 77445207545483181550084 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082E0AtanRatio) = N3.frac (119175634363) 1099511627776 := root129_rdn_cert (119175634363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (119175634363 : Int) * 1099511627776 = (119175634363 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082E0AtanRatio) = q11EdgeS005G006082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082E0AtanUp_exact : rup q11EdgeS005G006082E0AtanRatio = q11EdgeS005G006082E0AtanUp := by
  have hBridge1 : q11EdgeS005G006082E0AtanRatio = N3.frac (8394255689950113837437) (77445207545483181550084) := by simp only [q11EdgeS005G006082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (77445207545483181550084 : Nat) := by decide +kernel
  have hInt3 : ((119175634364 : Int)-1) * 77445207545483181550084 < (8394255689950113837437 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8394255689950113837437 : Int) * 1099511627776 ≤ (119175634364 : Int) * 77445207545483181550084 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082E0AtanRatio) = N3.frac (119175634364) 1099511627776 := root129_rup_cert (119175634364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082E0AtanUp = N3.frac (29793908591) (274877906944) := by simp only [q11EdgeS005G006082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (119175634364 : Int) * 274877906944 = (29793908591 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082E0AtanRatio) = q11EdgeS005G006082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082E0AtanH0 : Rat := ((8912701455530563262963014101206221474134295717468074712514360663700290378078187124816048634075600179693877021946044439325213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G006082E0AtanH1 : Rat := ((2449819336543306302678193106120198060966676983815102394530070887523039820640101413871564314005240283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G006082E0AtanH2 : Rat := ((1214243057781538866414987627348795580589179113939463691744479561190679900013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G006082E0AtanH3 : Rat := ((143379267384814421390119496086340997559521386140879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G006082E0AtanH4 : Rat := ((13170358529328509724026015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G006082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082E0AtanP1 : Rat := ((14202831825823466415769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G006082E0AtanP2 : Rat := ((201720431872623940659083367034749443571861361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G006082E0AtanP3 : Rat := ((2865001369719357651671265105817051205868543626469701616926452201609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G006082E0AtanP4 : Rat := ((40691132634877916582809983537749148963701343853166099481809988358718950862969262204772321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G006082E0AtanP5 : Rat := ((577929313615447959776452785045006407390543402479984811037902219026997190873648960746255315394498046700569129849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G006082E0AtanP6 : Rat := ((8208232848493795475195074763273560317601194272432042407551151995741698325836713984980646010516419927635651437811323882154163182188881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G006082E0AtanH6_exact : hsum (-q11EdgeS005G006082E0AtanDown ^ 2) 6 0 = q11EdgeS005G006082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge8 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (-14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082E0AtanH5_exact : hsum (-q11EdgeS005G006082E0AtanDown ^ 2) 5 1 = q11EdgeS005G006082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge8 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (-14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-14202831825823466415769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH6)) = q11EdgeS005G006082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E0AtanDown ^ 2) 5 0 q11EdgeS005G006082E0AtanH6 q11EdgeS005G006082E0AtanH5 q11EdgeS005G006082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5314e035a9d01639 : q11EdgeS005G006082E0AtanH4 = N3.frac (13170358529328509724026015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanH4_exact : hsum (-q11EdgeS005G006082E0AtanDown ^ 2) 4 2 = q11EdgeS005G006082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge8 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (-14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E0AtanH4 = N3.frac (13170358529328509724026015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5314e035a9d01639
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14202831825823466415769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14202831825823466415769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH5) = N3.frac (-14202831825823466415769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14202831825823466415769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13170358529328509724026015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH5)) = N3.frac (13170358529328509724026015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13170358529328509724026015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13170358529328509724026015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH5)) = q11EdgeS005G006082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E0AtanDown ^ 2) 4 1 q11EdgeS005G006082E0AtanH5 q11EdgeS005G006082E0AtanH4 q11EdgeS005G006082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_151b4fe109d5226e : q11EdgeS005G006082E0AtanH3 = N3.frac (143379267384814421390119496086340997559521386140879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanH3_exact : hsum (-q11EdgeS005G006082E0AtanDown ^ 2) 3 3 = q11EdgeS005G006082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge8 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (-14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E0AtanH3 = N3.frac (143379267384814421390119496086340997559521386140879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_151b4fe109d5226e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E0AtanH4 = N3.frac (13170358529328509724026015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5314e035a9d01639
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14202831825823466415769 : Int) * (13170358529328509724026015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-187056387277852501720757478938717340916562230535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH4) = N3.frac (-187056387277852501720757478938717340916562230535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-187056387277852501720757478938717340916562230535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143379267384814421390119496086340997559521386140879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH4)) = N3.frac (143379267384814421390119496086340997559521386140879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143379267384814421390119496086340997559521386140879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143379267384814421390119496086340997559521386140879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH4)) = q11EdgeS005G006082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E0AtanDown ^ 2) 3 2 q11EdgeS005G006082E0AtanH4 q11EdgeS005G006082E0AtanH3 q11EdgeS005G006082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10df4b5aa50fe474 : q11EdgeS005G006082E0AtanH2 = N3.frac (1214243057781538866414987627348795580589179113939463691744479561190679900013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanH2_exact : hsum (-q11EdgeS005G006082E0AtanDown ^ 2) 2 4 = q11EdgeS005G006082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge8 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (-14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E0AtanH2 = N3.frac (1214243057781538866414987627348795580589179113939463691744479561190679900013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10df4b5aa50fe474
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E0AtanH3 = N3.frac (143379267384814421390119496086340997559521386140879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_151b4fe109d5226e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14202831825823466415769 : Int) * (143379267384814421390119496086340997559521386140879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2036391621976294797247508133209390175853445319068049246758707261021120951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH3) = N3.frac (-2036391621976294797247508133209390175853445319068049246758707261021120951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2036391621976294797247508133209390175853445319068049246758707261021120951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214243057781538866414987627348795580589179113939463691744479561190679900013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH3)) = N3.frac (1214243057781538866414987627348795580589179113939463691744479561190679900013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214243057781538866414987627348795580589179113939463691744479561190679900013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214243057781538866414987627348795580589179113939463691744479561190679900013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH3)) = q11EdgeS005G006082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E0AtanDown ^ 2) 2 3 q11EdgeS005G006082E0AtanH3 q11EdgeS005G006082E0AtanH2 q11EdgeS005G006082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00f79db498b5444d : q11EdgeS005G006082E0AtanH1 = N3.frac (2449819336543306302678193106120198060966676983815102394530070887523039820640101413871564314005240283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanH1_exact : hsum (-q11EdgeS005G006082E0AtanDown ^ 2) 1 5 = q11EdgeS005G006082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge8 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (-14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E0AtanH1 = N3.frac (2449819336543306302678193106120198060966676983815102394530070887523039820640101413871564314005240283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00f79db498b5444d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E0AtanH2 = N3.frac (1214243057781538866414987627348795580589179113939463691744479561190679900013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10df4b5aa50fe474
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14202831825823466415769 : Int) * (1214243057781538866414987627348795580589179113939463691744479561190679900013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17245689945344842488056964505634631399446739506831554758762169511623962636538421404956896406504997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH2) = N3.frac (-17245689945344842488056964505634631399446739506831554758762169511623962636538421404956896406504997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17245689945344842488056964505634631399446739506831554758762169511623962636538421404956896406504997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449819336543306302678193106120198060966676983815102394530070887523039820640101413871564314005240283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH2)) = N3.frac (2449819336543306302678193106120198060966676983815102394530070887523039820640101413871564314005240283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449819336543306302678193106120198060966676983815102394530070887523039820640101413871564314005240283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449819336543306302678193106120198060966676983815102394530070887523039820640101413871564314005240283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH2)) = q11EdgeS005G006082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E0AtanDown ^ 2) 1 4 q11EdgeS005G006082E0AtanH2 q11EdgeS005G006082E0AtanH1 q11EdgeS005G006082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9154297be1cda1b4 : q11EdgeS005G006082E0AtanH0 = N3.frac (8912701455530563262963014101206221474134295717468074712514360663700290378078187124816048634075600179693877021946044439325213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanH0_exact : hsum (-q11EdgeS005G006082E0AtanDown ^ 2) 0 6 = q11EdgeS005G006082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge8 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (-14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082E0AtanH0 = N3.frac (8912701455530563262963014101206221474134295717468074712514360663700290378078187124816048634075600179693877021946044439325213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9154297be1cda1b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082E0AtanH1 = N3.frac (2449819336543306302678193106120198060966676983815102394530070887523039820640101413871564314005240283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00f79db498b5444d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14202831825823466415769 : Int) * (2449819336543306302678193106120198060966676983815102394530070887523039820640101413871564314005240283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-34794372040575000194745829784214670418134854685184759443874006713053632210167614575672515040077406231527468939525625222627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH1) = N3.frac (-34794372040575000194745829784214670418134854685184759443874006713053632210167614575672515040077406231527468939525625222627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-34794372040575000194745829784214670418134854685184759443874006713053632210167614575672515040077406231527468939525625222627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8912701455530563262963014101206221474134295717468074712514360663700290378078187124816048634075600179693877021946044439325213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH1)) = N3.frac (8912701455530563262963014101206221474134295717468074712514360663700290378078187124816048634075600179693877021946044439325213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8912701455530563262963014101206221474134295717468074712514360663700290378078187124816048634075600179693877021946044439325213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8912701455530563262963014101206221474134295717468074712514360663700290378078187124816048634075600179693877021946044439325213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082E0AtanDown ^ 2)) * q11EdgeS005G006082E0AtanH1)) = q11EdgeS005G006082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082E0AtanDown ^ 2) 0 5 q11EdgeS005G006082E0AtanH1 q11EdgeS005G006082E0AtanH0 q11EdgeS005G006082E0AtanH1_exact hBridge33
theorem q11EdgeS005G006082E0AtanP0_exact : (q11EdgeS005G006082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G006082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_45ec3764a55f1e40 : q11EdgeS005G006082E0AtanP1 = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanP1_exact : (q11EdgeS005G006082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G006082E0AtanP1 = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45ec3764a55f1e40
  have hBridge2 : q11EdgeS005G006082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge10 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14202831825823466415769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E0AtanP0 * (q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14202831825823466415769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14202831825823466415769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E0AtanP0 * (q11EdgeS005G006082E0AtanDown ^ 2)) = q11EdgeS005G006082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0AtanDown ^ 2) 0 q11EdgeS005G006082E0AtanP0 q11EdgeS005G006082E0AtanP1 q11EdgeS005G006082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8be48cc368f70bb : q11EdgeS005G006082E0AtanP2 = N3.frac (201720431872623940659083367034749443571861361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanP2_exact : (q11EdgeS005G006082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G006082E0AtanP2 = N3.frac (201720431872623940659083367034749443571861361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8be48cc368f70bb
  have hBridge2 : q11EdgeS005G006082E0AtanP1 = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45ec3764a55f1e40
  have hBridge3 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge10 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14202831825823466415769 : Int) * (14202831825823466415769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (201720431872623940659083367034749443571861361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E0AtanP1 * (q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (201720431872623940659083367034749443571861361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (201720431872623940659083367034749443571861361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (201720431872623940659083367034749443571861361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E0AtanP1 * (q11EdgeS005G006082E0AtanDown ^ 2)) = q11EdgeS005G006082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0AtanDown ^ 2) 1 q11EdgeS005G006082E0AtanP1 q11EdgeS005G006082E0AtanP2 q11EdgeS005G006082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_afec68f147e451a2 : q11EdgeS005G006082E0AtanP3 = N3.frac (2865001369719357651671265105817051205868543626469701616926452201609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanP3_exact : (q11EdgeS005G006082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G006082E0AtanP3 = N3.frac (2865001369719357651671265105817051205868543626469701616926452201609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_afec68f147e451a2
  have hBridge2 : q11EdgeS005G006082E0AtanP2 = N3.frac (201720431872623940659083367034749443571861361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8be48cc368f70bb
  have hBridge3 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge10 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (201720431872623940659083367034749443571861361 : Int) * (14202831825823466415769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2865001369719357651671265105817051205868543626469701616926452201609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E0AtanP2 * (q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (2865001369719357651671265105817051205868543626469701616926452201609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2865001369719357651671265105817051205868543626469701616926452201609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2865001369719357651671265105817051205868543626469701616926452201609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E0AtanP2 * (q11EdgeS005G006082E0AtanDown ^ 2)) = q11EdgeS005G006082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0AtanDown ^ 2) 2 q11EdgeS005G006082E0AtanP2 q11EdgeS005G006082E0AtanP3 q11EdgeS005G006082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_811b077d6bb5b3de : q11EdgeS005G006082E0AtanP4 = N3.frac (40691132634877916582809983537749148963701343853166099481809988358718950862969262204772321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanP4_exact : (q11EdgeS005G006082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G006082E0AtanP4 = N3.frac (40691132634877916582809983537749148963701343853166099481809988358718950862969262204772321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_811b077d6bb5b3de
  have hBridge2 : q11EdgeS005G006082E0AtanP3 = N3.frac (2865001369719357651671265105817051205868543626469701616926452201609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_afec68f147e451a2
  have hBridge3 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge10 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2865001369719357651671265105817051205868543626469701616926452201609 : Int) * (14202831825823466415769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (40691132634877916582809983537749148963701343853166099481809988358718950862969262204772321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E0AtanP3 * (q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (40691132634877916582809983537749148963701343853166099481809988358718950862969262204772321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40691132634877916582809983537749148963701343853166099481809988358718950862969262204772321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (40691132634877916582809983537749148963701343853166099481809988358718950862969262204772321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E0AtanP3 * (q11EdgeS005G006082E0AtanDown ^ 2)) = q11EdgeS005G006082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0AtanDown ^ 2) 3 q11EdgeS005G006082E0AtanP3 q11EdgeS005G006082E0AtanP4 q11EdgeS005G006082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff36c776d63a5698 : q11EdgeS005G006082E0AtanP5 = N3.frac (577929313615447959776452785045006407390543402479984811037902219026997190873648960746255315394498046700569129849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanP5_exact : (q11EdgeS005G006082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G006082E0AtanP5 = N3.frac (577929313615447959776452785045006407390543402479984811037902219026997190873648960746255315394498046700569129849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff36c776d63a5698
  have hBridge2 : q11EdgeS005G006082E0AtanP4 = N3.frac (40691132634877916582809983537749148963701343853166099481809988358718950862969262204772321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_811b077d6bb5b3de
  have hBridge3 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge10 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40691132634877916582809983537749148963701343853166099481809988358718950862969262204772321 : Int) * (14202831825823466415769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (577929313615447959776452785045006407390543402479984811037902219026997190873648960746255315394498046700569129849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E0AtanP4 * (q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (577929313615447959776452785045006407390543402479984811037902219026997190873648960746255315394498046700569129849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (577929313615447959776452785045006407390543402479984811037902219026997190873648960746255315394498046700569129849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (577929313615447959776452785045006407390543402479984811037902219026997190873648960746255315394498046700569129849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E0AtanP4 * (q11EdgeS005G006082E0AtanDown ^ 2)) = q11EdgeS005G006082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0AtanDown ^ 2) 4 q11EdgeS005G006082E0AtanP4 q11EdgeS005G006082E0AtanP5 q11EdgeS005G006082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e57a5a8d1e7dc54f : q11EdgeS005G006082E0AtanP6 = N3.frac (8208232848493795475195074763273560317601194272432042407551151995741698325836713984980646010516419927635651437811323882154163182188881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanP6_exact : (q11EdgeS005G006082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G006082E0AtanP6 = N3.frac (8208232848493795475195074763273560317601194272432042407551151995741698325836713984980646010516419927635651437811323882154163182188881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e57a5a8d1e7dc54f
  have hBridge2 : q11EdgeS005G006082E0AtanP5 = N3.frac (577929313615447959776452785045006407390543402479984811037902219026997190873648960746255315394498046700569129849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff36c776d63a5698
  have hBridge3 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119175634363 : Int) * (119175634363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14202831825823466415769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082E0AtanDown ^ 2) = (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanDown) := pow_two q11EdgeS005G006082E0AtanDown
  have hBridge10 : (q11EdgeS005G006082E0AtanDown ^ 2) = N3.frac (14202831825823466415769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (577929313615447959776452785045006407390543402479984811037902219026997190873648960746255315394498046700569129849 : Int) * (14202831825823466415769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8208232848493795475195074763273560317601194272432042407551151995741698325836713984980646010516419927635651437811323882154163182188881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082E0AtanP5 * (q11EdgeS005G006082E0AtanDown ^ 2)) = N3.frac (8208232848493795475195074763273560317601194272432042407551151995741698325836713984980646010516419927635651437811323882154163182188881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8208232848493795475195074763273560317601194272432042407551151995741698325836713984980646010516419927635651437811323882154163182188881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8208232848493795475195074763273560317601194272432042407551151995741698325836713984980646010516419927635651437811323882154163182188881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082E0AtanP5 * (q11EdgeS005G006082E0AtanDown ^ 2)) = q11EdgeS005G006082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082E0AtanDown ^ 2) 5 q11EdgeS005G006082E0AtanP5 q11EdgeS005G006082E0AtanP6 q11EdgeS005G006082E0AtanP5_exact hBridge19
def q11EdgeS005G006082E0AtanSeries : QI := ⟨((16693209244158321250699962266729279143498231281403864986471936092581153886486037370509144006608557869417414225191468546663383653457791175858199266483835425396477 : Rat) / (45045 * 2 ^ 520)), ((16693209244305719488151005082227507038532242784181425355755593709985927062133177416566901227617951210477994438865101406847560323532083409490410343243353882749187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G006082E0AtanShifted : QI := ⟨((11080404614266651399677792490806768487450194182862276876429289403806312869702774898299283281132568990083925601197261877979942177289587265975345612961317054223210593236719232109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11080404614280708391026598416252183941584152175752145712643317616730531121096114708605571391613589636130994250792563550953446513288847869046305863504362296100096836918835420051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G006082E0AtanPositive : QI := ⟨((12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G006082E0AtanValue : QI := ⟨((450429840881 : Rat) / 549755813888), ((225214920441 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a9b9cd83508fbb40 : q11EdgeS005G006082E0AtanSeries.lo = N3.frac (16693209244158321250699962266729279143498231281403864986471936092581153886486037370509144006608557869417414225191468546663383653457791175858199266483835425396477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10a86671b11b364d : q11EdgeS005G006082E0AtanSeries.hi = N3.frac (16693209244305719488151005082227507038532242784181425355755593709985927062133177416566901227617951210477994438865101406847560323532083409490410343243353882749187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanSeries_exact : atser q11EdgeS005G006082E0AtanRatio = q11EdgeS005G006082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082E0AtanRatio q11EdgeS005G006082E0AtanDown q11EdgeS005G006082E0AtanUp q11EdgeS005G006082E0AtanH0 q11EdgeS005G006082E0AtanP6 q11EdgeS005G006082E0AtanSeries
    q11EdgeS005G006082E0AtanDown_exact q11EdgeS005G006082E0AtanUp_exact q11EdgeS005G006082E0AtanH0_exact q11EdgeS005G006082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E0AtanDown = N3.frac (119175634363) (1099511627776) := by simp only [q11EdgeS005G006082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082E0AtanUp = N3.frac (29793908591) (274877906944) := by simp only [q11EdgeS005G006082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082E0AtanH0 = N3.frac (8912701455530563262963014101206221474134295717468074712514360663700290378078187124816048634075600179693877021946044439325213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9154297be1cda1b4
  have hBridge7 : q11EdgeS005G006082E0AtanP6 = N3.frac (8208232848493795475195074763273560317601194272432042407551151995741698325836713984980646010516419927635651437811323882154163182188881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e57a5a8d1e7dc54f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (119175634363 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G006082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (119175634363 : Int) * (8912701455530563262963014101206221474134295717468074712514360663700290378078187124816048634075600179693877021946044439325213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1062176849850888311598320388517765727662227688383492024064177786843855812714773059412971655649019309514974585237329118815170922935094319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanH0) = N3.frac (1062176849850888311598320388517765727662227688383492024064177786843855812714773059412971655649019309514974585237329118815170922935094319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (119175634363 : Int) * (8208232848493795475195074763273560317601194272432042407551151995741698325836713984980646010516419927635651437811323882154163182188881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (978221356718462544825952066086338605355666081863490896727626320463950372672565461915462142580839514103673314835917567960574252198778636060117803 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanP6) = N3.frac (978221356718462544825952066086338605355666081863490896727626320463950372672565461915462142580839514103673314835917567960574252198778636060117803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (978221356718462544825952066086338605355666081863490896727626320463950372672565461915462142580839514103673314835917567960574252198778636060117803 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (978221356718462544825952066086338605355666081863490896727626320463950372672565461915462142580839514103673314835917567960574252198778636060117803 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanP6) / (13 : Rat)) = N3.frac (978221356718462544825952066086338605355666081863490896727626320463950372672565461915462142580839514103673314835917567960574252198778636060117803) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1062176849850888311598320388517765727662227688383492024064177786843855812714773059412971655649019309514974585237329118815170922935094319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (978221356718462544825952066086338605355666081863490896727626320463950372672565461915462142580839514103673314835917567960574252198778636060117803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16693209244158321250699962266729279143498231281403864986471936092581153886486037370509144006608557869417414225191468546663383653457791175858199266483835425396477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanH0) - ((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanP6) / (13 : Rat))) = N3.frac (16693209244158321250699962266729279143498231281403864986471936092581153886486037370509144006608557869417414225191468546663383653457791175858199266483835425396477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1062176849850888311598320388517765727662227688383492024064177786843855812714773059412971655649019309514974585237329118815170922935094319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (978221356718462544825952066086338605355666081863490896727626320463950372672565461915462142580839514103673314835917567960574252198778636060117803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16693209244165100324702021212164922991316209607938979752419250084495476336886852546591764885259632022065499443024207002735196562203757955425936802431732041771267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanH0) + ((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanP6) / (13 : Rat))) = N3.frac (16693209244165100324702021212164922991316209607938979752419250084495476336886852546591764885259632022065499443024207002735196562203757955425936802431732041771267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((29793908591 : Int) * 1099511627776 - (119175634363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G006082E0AtanUp - q11EdgeS005G006082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16693209244165100324702021212164922991316209607938979752419250084495476336886852546591764885259632022065499443024207002735196562203757955425936802431732041771267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16693209244305719488151005082227507038532242784181425355755593709985927062133177416566901227617951210477994438865101406847560323532083409490410343243353882749187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanH0) + ((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G006082E0AtanUp - q11EdgeS005G006082E0AtanDown)) = N3.frac (16693209244305719488151005082227507038532242784181425355755593709985927062133177416566901227617951210477994438865101406847560323532083409490410343243353882749187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G006082E0AtanSeries.lo = N3.frac (16693209244158321250699962266729279143498231281403864986471936092581153886486037370509144006608557869417414225191468546663383653457791175858199266483835425396477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9b9cd83508fbb40
  have hBridge52 : q11EdgeS005G006082E0AtanSeries.hi = N3.frac (16693209244305719488151005082227507038532242784181425355755593709985927062133177416566901227617951210477994438865101406847560323532083409490410343243353882749187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10a86671b11b364d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16693209244158321250699962266729279143498231281403864986471936092581153886486037370509144006608557869417414225191468546663383653457791175858199266483835425396477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16693209244158321250699962266729279143498231281403864986471936092581153886486037370509144006608557869417414225191468546663383653457791175858199266483835425396477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanH0) - ((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanP6) / (13 : Rat))) = q11EdgeS005G006082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16693209244305719488151005082227507038532242784181425355755593709985927062133177416566901227617951210477994438865101406847560323532083409490410343243353882749187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16693209244305719488151005082227507038532242784181425355755593709985927062133177416566901227617951210477994438865101406847560323532083409490410343243353882749187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanH0) + ((q11EdgeS005G006082E0AtanDown * q11EdgeS005G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G006082E0AtanUp - q11EdgeS005G006082E0AtanDown)) = q11EdgeS005G006082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3ee42b1924c13887 : q11EdgeS005G006082E0AtanShifted.lo = N3.frac (11080404614266651399677792490806768487450194182862276876429289403806312869702774898299283281132568990083925601197261877979942177289587265975345612961317054223210593236719232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23b1004e32a1fe0c : q11EdgeS005G006082E0AtanShifted.hi = N3.frac (11080404614280708391026598416252183941584152175752145712643317616730531121096114708605571391613589636130994250792563550953446513288847869046305863504362296100096836918835420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanShifted_exact : atanS q11EdgeS005G006082E0AtanReduced = q11EdgeS005G006082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082E0AtanReduced q11EdgeS005G006082E0AtanRatio q11EdgeS005G006082E0AtanIndex q11EdgeS005G006082E0AtanSeries q11EdgeS005G006082E0AtanShifted
    q11EdgeS005G006082E0AtanIndex_exact q11EdgeS005G006082E0AtanRatio_exact q11EdgeS005G006082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082E0AtanSeries.lo = N3.frac (16693209244158321250699962266729279143498231281403864986471936092581153886486037370509144006608557869417414225191468546663383653457791175858199266483835425396477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9b9cd83508fbb40
  have hBridge9 : q11EdgeS005G006082E0AtanSeries.hi = N3.frac (16693209244305719488151005082227507038532242784181425355755593709985927062133177416566901227617951210477994438865101406847560323532083409490410343243353882749187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10a86671b11b364d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16693209244158321250699962266729279143498231281403864986471936092581153886486037370509144006608557869417414225191468546663383653457791175858199266483835425396477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11080404614266651399677792490806768487450194182862276876429289403806312869702774898299283281132568990083925601197261877979942177289587265975345612961317054223210593236719232109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G006082E0AtanSeries.lo) = N3.frac (11080404614266651399677792490806768487450194182862276876429289403806312869702774898299283281132568990083925601197261877979942177289587265975345612961317054223210593236719232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16693209244305719488151005082227507038532242784181425355755593709985927062133177416566901227617951210477994438865101406847560323532083409490410343243353882749187 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11080404614280708391026598416252183941584152175752145712643317616730531121096114708605571391613589636130994250792563550953446513288847869046305863504362296100096836918835420051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G006082E0AtanSeries.hi) = N3.frac (11080404614280708391026598416252183941584152175752145712643317616730531121096114708605571391613589636130994250792563550953446513288847869046305863504362296100096836918835420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082E0AtanShifted.lo = N3.frac (11080404614266651399677792490806768487450194182862276876429289403806312869702774898299283281132568990083925601197261877979942177289587265975345612961317054223210593236719232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ee42b1924c13887
  have hBridge21 : q11EdgeS005G006082E0AtanShifted.hi = N3.frac (11080404614280708391026598416252183941584152175752145712643317616730531121096114708605571391613589636130994250792563550953446513288847869046305863504362296100096836918835420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23b1004e32a1fe0c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11080404614266651399677792490806768487450194182862276876429289403806312869702774898299283281132568990083925601197261877979942177289587265975345612961317054223210593236719232109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11080404614266651399677792490806768487450194182862276876429289403806312869702774898299283281132568990083925601197261877979942177289587265975345612961317054223210593236719232109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G006082E0AtanSeries.lo) = q11EdgeS005G006082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11080404614280708391026598416252183941584152175752145712643317616730531121096114708605571391613589636130994250792563550953446513288847869046305863504362296100096836918835420051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11080404614280708391026598416252183941584152175752145712643317616730531121096114708605571391613589636130994250792563550953446513288847869046305863504362296100096836918835420051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G006082E0AtanSeries.hi) = q11EdgeS005G006082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a95866f6738ef477 : q11EdgeS005G006082E0AtanPositive.lo = N3.frac (12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39c06d5fbfb4eafb : q11EdgeS005G006082E0AtanPositive.hi = N3.frac (12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082E0AtanPositive_exact : atanP q11EdgeS005G006082E0AtanMagnitude = q11EdgeS005G006082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082E0AtanMagnitude q11EdgeS005G006082E0AtanReduced q11EdgeS005G006082E0AtanShifted q11EdgeS005G006082E0AtanPositive
    q11EdgeS005G006082E0AtanReduced_exact q11EdgeS005G006082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E0AtanMagnitude = N3.frac (11383922524483295387521) (10636505815850000000000) := by simp only [q11EdgeS005G006082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 10636505815850000000000 < (11383922524483295387521 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G006082E0AtanShifted.lo = N3.frac (11080404614266651399677792490806768487450194182862276876429289403806312869702774898299283281132568990083925601197261877979942177289587265975345612961317054223210593236719232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ee42b1924c13887
  have hBridge24 : q11EdgeS005G006082E0AtanShifted.hi = N3.frac (11080404614280708391026598416252183941584152175752145712643317616730531121096114708605571391613589636130994250792563550953446513288847869046305863504362296100096836918835420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23b1004e32a1fe0c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11080404614280708391026598416252183941584152175752145712643317616730531121096114708605571391613589636130994250792563550953446513288847869046305863504362296100096836918835420051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082E0AtanShifted.hi) = N3.frac (12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11080404614266651399677792490806768487450194182862276876429289403806312869702774898299283281132568990083925601197261877979942177289587265975345612961317054223210593236719232109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082E0AtanShifted.lo) = N3.frac (12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G006082E0AtanPositive.lo = N3.frac (12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a95866f6738ef477
  have hBridge46 : q11EdgeS005G006082E0AtanPositive.hi = N3.frac (12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39c06d5fbfb4eafb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082E0AtanShifted.hi) = q11EdgeS005G006082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082E0AtanShifted.lo) = q11EdgeS005G006082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G006082E0AtanValue_exact : atanI q11EdgeS005G006082E0AtanArgument = q11EdgeS005G006082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082E0AtanArgument q11EdgeS005G006082E0AtanMagnitude q11EdgeS005G006082E0AtanPositive q11EdgeS005G006082E0AtanValue
    q11EdgeS005G006082E0AtanMagnitude_exact q11EdgeS005G006082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E0AtanArgument = N3.frac (11383922524483295387521) (10636505815850000000000) := by simp only [q11EdgeS005G006082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (11383922524483295387521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082E0AtanPositive.lo = N3.frac (12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a95866f6738ef477
  have hBridge10 : q11EdgeS005G006082E0AtanPositive.hi = N3.frac (12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39c06d5fbfb4eafb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (900859681762 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9603694019652313333026104029827534833625584141687509386632271385238144755764295665356341942404319351823376148678872109373202605332697952330436108867026104143018649228970819584 rfl
  have hInt13 : (12080968364179788538946370211613214515345280638179780845244464709942086033088586944003034556086297715355682575205289543456782702170884226360797908474252648043388082813310592109 : Int) * 1099511627776 < ((900859681762 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5141293973615857720448308959532385547534279954713475957595214582350889930140560867115348188477715924062792919973722230487816526778242800678282243659318087856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS005G006082E0AtanPositive.lo) = N3.frac (900859681762) 1099511627776 := root129_rdn_cert (900859681762 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((900859681764 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10314531547004323910033847277362318403897259583221624238264249834637958852149430144845857148006349987905418637027331330848024176530653247086075900204072519977612876039151681535 rfl
  have hInt17 : (12080968364193845530368901077024970824746610696016449283364292243348309211203064184147267839996842644065109675455001392809717883513407801131063254677852593685317918258058501011 : Int) * 1099511627776 ≤ (900859681764 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4430456446263847143440565711997601977262604513179361105963236132951075833755426387625832982875685287980750431625263009012994955580287505922642452322271672022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS005G006082E0AtanPositive.hi) = N3.frac (900859681764) 1099511627776 := root129_rup_cert (900859681764 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082E0AtanValue.lo = N3.frac (450429840881) (549755813888) := by simp only [q11EdgeS005G006082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082E0AtanValue.hi = N3.frac (225214920441) (274877906944) := by simp only [q11EdgeS005G006082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (900859681762 : Int) * 549755813888 = (450429840881 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082E0AtanPositive.lo) = q11EdgeS005G006082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (900859681764 : Int) * 274877906944 = (225214920441 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082E0AtanPositive.hi) = q11EdgeS005G006082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082E0 : EV := ⟨⟨((47015598241 : Rat) / 137438953472), ((188062393197 : Rat) / 549755813888)⟩, ⟨((1131116159503 : Rat) / 2199023255552), ((282779040065 : Rat) / 549755813888)⟩, ⟨((450429840881 : Rat) / 549755813888), ((225214920441 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G006082E0AtU_exact : edge q11EdgeS005G006082E0U q11EdgeS005G006082Y = q11EdgeS005G006082E0 := by
  refine q11Edge082_exact q11EdgeS005G006082E0U q11EdgeS005G006082Y q11EdgeS005G006082E0LogArgument q11EdgeS005G006082E0AtanArgument q11EdgeS005G006082E0LogValue q11EdgeS005G006082E0AtanValue q11EdgeS005G006082E0
    q11EdgeS005G006082E0LogArgument_exact q11EdgeS005G006082E0AtanArgument_exact q11EdgeS005G006082E0LogValue_exact q11EdgeS005G006082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082E0U = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (11383922524483295387521 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082E0LogValue.lo = N3.frac (1131116159503) (1099511627776) := by simp only [q11EdgeS005G006082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082E0LogValue.hi = N3.frac (282779040065) (274877906944) := by simp only [q11EdgeS005G006082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1131116159503 : Int) * (2199023255552 : Int) = (1131116159503 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.lo) = N3.frac (1131116159503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (282779040065 : Int) * (549755813888 : Int) = (282779040065 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.hi) = N3.frac (282779040065) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082E0AtanValue.lo = N3.frac (450429840881) (549755813888) := by simp only [q11EdgeS005G006082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082E0AtanValue.hi = N3.frac (225214920441) (274877906944) := by simp only [q11EdgeS005G006082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1131116159503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1067907096049 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1067907096049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11383922524483295387521 : Int) * (-1067907096049 : Int) * (20483381524502112851480060887040000 : Int) = (-12156971644767757081497427223004529 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.lo) - (1 : Rat))) = N3.frac (-12156971644767757081497427223004529) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (450429840881 : Int) * (8001320908008637832609398784 : Int) = (7485936909629916543381015625 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082E0AtanValue.lo) = N3.frac (7485936909629916543381015625) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-12156971644767757081497427223004529 : Int) * 8001320908008637832609398784 + (7485936909629916543381015625 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (7007026843884829269557972776995471 : Int) * 20483381524502112851480060887040000 * 8001320908008637832609398784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E0AtanValue.lo)) = N3.frac (7007026843884829269557972776995471) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((282779040065 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-266976773823 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.hi) - (1 : Rat)) = N3.frac (-266976773823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (11383922524483295387521 : Int) * (-266976773823 : Int) * (5120845381125528212870015221760000 : Int) = (-3039242909037531932615893153662783 : Int) * 9314763485464078645000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3039242909037531932615893153662783) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (225214920441 : Int) * (4000660454004318916304699392 : Int) = (3742968454823268041859140625 : Int) * 1862952697092815729 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082E0AtanValue.hi) = N3.frac (3742968454823268041859140625) (4000660454004318916304699392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3039242909037531932615893153662783 : Int) * 4000660454004318916304699392 + (3742968454823268041859140625 : Int) * 5120845381125528212870015221760000) * (5120845381125528212870015221760000 : Int) = (1751756713136251160963806846337217 : Int) * 5120845381125528212870015221760000 * 4000660454004318916304699392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E0AtanValue.hi)) = N3.frac (1751756713136251160963806846337217) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt79 : (376124785928 : Int) * 20483381524502112851480060887040000 ≤ (7007026843884829269557972776995471 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7007026843884829269557972776995471 : Int) * 1099511627776 < ((376124785928 : Int)+1) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E0AtanValue.lo))) = N3.frac (376124785928) 1099511627776 := root129_rdn_cert (376124785928 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5120845381125528212870015221760000 : Nat) := by decide +kernel
  have hInt83 : ((376124786394 : Int)-1) * 5120845381125528212870015221760000 < (1751756713136251160963806846337217 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1751756713136251160963806846337217 : Int) * 1099511627776 ≤ (376124786394 : Int) * 5120845381125528212870015221760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E0AtanValue.hi))) = N3.frac (376124786394) 1099511627776 := root129_rup_cert (376124786394 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082E0.g.lo = N3.frac (47015598241) (137438953472) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (376124785928 : Int) * 137438953472 = (47015598241 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E0AtanValue.lo))) = q11EdgeS005G006082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082E0.g.hi = N3.frac (188062393197) (549755813888) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (376124786394 : Int) * 549755813888 = (188062393197 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082E0AtanValue.hi))) = q11EdgeS005G006082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082E0.l.lo = N3.frac (1131116159503) (2199023255552) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1131116159503 : Int) * 2199023255552 = (1131116159503 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.lo) = q11EdgeS005G006082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082E0.l.hi = N3.frac (282779040065) (549755813888) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (282779040065 : Int) * 549755813888 = (282779040065 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082E0LogValue.hi) = q11EdgeS005G006082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082E0.a.lo = N3.frac (450429840881) (549755813888) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (450429840881 : Int) * 549755813888 = (450429840881 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082E0AtanValue.lo = q11EdgeS005G006082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082E0.a.hi = N3.frac (225214920441) (274877906944) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (225214920441 : Int) * 274877906944 = (225214920441 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082E0AtanValue.hi = q11EdgeS005G006082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082E0_exact : edge (q11EdgeS005G006082X) q11EdgeS005G006082Y = q11EdgeS005G006082E0 := by
  rw [q11EdgeS005G006082E0U_exact]
  exact q11EdgeS005G006082E0AtU_exact

end Li2Lean.P0.Q11Data
end
