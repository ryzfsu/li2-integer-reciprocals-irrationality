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

def q11EdgeS005G006082F03U : Rat := ((43985594723607570645021 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082F03LogArgument : Rat := ((2047867799160065033155562449737057233992090441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082F03AtanArgument : Rat := ((43985594723607570645021 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082F03U_exact : q11EdgeS005G006082X + frequencyEdge 3 = q11EdgeS005G006082F03U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 2 + (7 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (43985594723607570645021 : Int) * 9314763485464078645000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X + frequencyEdge 3) = N3.frac (43985594723607570645021) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082F03U = N3.frac (43985594723607570645021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (43985594723607570645021 : Int) * 9314763485464078645000 = (43985594723607570645021 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X + frequencyEdge 3) = q11EdgeS005G006082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082F03LogArgument_exact : q11EdgeS005G006082F03U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082F03LogArgument := by
  have hBridge1 : q11EdgeS005G006082F03U = N3.frac (43985594723607570645021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (43985594723607570645021 : Int) * (43985594723607570645021 : Int) * (86764818790134910858443924638745036025000000 : Int) = (1934732543189454159044339949737057233992090441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F03U * q11EdgeS005G006082F03U) = N3.frac (1934732543189454159044339949737057233992090441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03U ^ 2) = (q11EdgeS005G006082F03U * q11EdgeS005G006082F03U) := pow_two q11EdgeS005G006082F03U
  have hBridge8 : (q11EdgeS005G006082F03U ^ 2) = N3.frac (1934732543189454159044339949737057233992090441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1934732543189454159044339949737057233992090441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (2047867799160065033155562449737057233992090441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082F03U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (2047867799160065033155562449737057233992090441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082F03LogArgument = N3.frac (2047867799160065033155562449737057233992090441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2047867799160065033155562449737057233992090441 : Int) * 86764818790134910858443924638745036025000000 = (2047867799160065033155562449737057233992090441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082F03U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082F03AtanArgument_exact : q11EdgeS005G006082F03U / q11EdgeS005G006082Y = q11EdgeS005G006082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G006082F03U = N3.frac (43985594723607570645021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (43985594723607570645021 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (43985594723607570645021 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F03U / q11EdgeS005G006082Y) = N3.frac (43985594723607570645021) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082F03AtanArgument = N3.frac (43985594723607570645021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (43985594723607570645021 : Int) * 10636505815850000000000 = (43985594723607570645021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F03U / q11EdgeS005G006082Y) = q11EdgeS005G006082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082F03LogK : Int := 5
def q11EdgeS005G006082F03LogDown : Rat := ((405488092827 : Rat) / 549755813888)
def q11EdgeS005G006082F03LogUp : Rat := ((810976185655 : Rat) / 1099511627776)
def q11EdgeS005G006082F03LogY : Rat := ((-144267721061 : Rat) / 955243906715)
theorem q11EdgeS005G006082F03LogK_exact : logRed q11EdgeS005G006082F03LogArgument = q11EdgeS005G006082F03LogK := by
  have hBridge1 : q11EdgeS005G006082F03LogArgument = N3.frac (2047867799160065033155562449737057233992090441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2338117367492090736086629359691863045320839 : Int) * 2047867799160065033155562449737057233992090441 + (55185446524419667074176029427999644560329006 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082F03LogArgument.num = (2047867799160065033155562449737057233992090441 : Int) ∧ q11EdgeS005G006082F03LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (-2338117367492090736086629359691863045320839) (55185446524419667074176029427999644560329006) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2047867799160065033155562449737057233992090441 := by decide +kernel
  have hInt6 : (2047867799160065033155562449737057233992090441 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2047867799160065033155562449737057233992090441 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 86764818790134910858443924638745036025000000 := by decide +kernel
  have hInt9 : (86764818790134910858443924638745036025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 86764818790134910858443924638745036025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2776474201284317147470205588439841152800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2047867799160065033155562449737057233992090441 : Int) * 1 * (2776474201284317147470205588439841152800000000 : Int) = (2047867799160065033155562449737057233992090441 : Int) * 86764818790134910858443924638745036025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F03LogArgument / pow2z (5 : Int)) = N3.frac (2047867799160065033155562449737057233992090441) (2776474201284317147470205588439841152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2776474201284317147470205588439841152800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2047867799160065033155562449737057233992090441 : Int) * 3 ≤ (4 : Int) * 2776474201284317147470205588439841152800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2776474201284317147470205588439841152800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2776474201284317147470205588439841152800000000 ≤ (2047867799160065033155562449737057233992090441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 145 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2047867799160065033155562449737057233992090441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G006082F03LogDown_exact : rdn (q11EdgeS005G006082F03LogArgument / pow2z q11EdgeS005G006082F03LogK) = q11EdgeS005G006082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F03LogArgument = N3.frac (2047867799160065033155562449737057233992090441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2776474201284317147470205588439841152800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2047867799160065033155562449737057233992090441 : Int) * 1 * (2776474201284317147470205588439841152800000000 : Int) = (2047867799160065033155562449737057233992090441 : Int) * 86764818790134910858443924638745036025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F03LogArgument / pow2z q11EdgeS005G006082F03LogK) = N3.frac (2047867799160065033155562449737057233992090441) (2776474201284317147470205588439841152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2776474201284317147470205588439841152800000000 : Nat) := by decide +kernel
  have hInt17 : (810976185654 : Int) * 2776474201284317147470205588439841152800000000 ≤ (2047867799160065033155562449737057233992090441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2047867799160065033155562449737057233992090441 : Int) * 1099511627776 < ((810976185654 : Int)+1) * 2776474201284317147470205588439841152800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082F03LogArgument / pow2z q11EdgeS005G006082F03LogK)) = N3.frac (810976185654) 1099511627776 := root129_rdn_cert (810976185654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F03LogDown = N3.frac (405488092827) (549755813888) := by simp only [q11EdgeS005G006082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (810976185654 : Int) * 549755813888 = (405488092827 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082F03LogArgument / pow2z q11EdgeS005G006082F03LogK)) = q11EdgeS005G006082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F03LogUp_exact : rup (q11EdgeS005G006082F03LogArgument / pow2z q11EdgeS005G006082F03LogK) = q11EdgeS005G006082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F03LogArgument = N3.frac (2047867799160065033155562449737057233992090441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2776474201284317147470205588439841152800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2047867799160065033155562449737057233992090441 : Int) * 1 * (2776474201284317147470205588439841152800000000 : Int) = (2047867799160065033155562449737057233992090441 : Int) * 86764818790134910858443924638745036025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F03LogArgument / pow2z q11EdgeS005G006082F03LogK) = N3.frac (2047867799160065033155562449737057233992090441) (2776474201284317147470205588439841152800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2776474201284317147470205588439841152800000000 : Nat) := by decide +kernel
  have hInt17 : ((810976185655 : Int)-1) * 2776474201284317147470205588439841152800000000 < (2047867799160065033155562449737057233992090441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2047867799160065033155562449737057233992090441 : Int) * 1099511627776 ≤ (810976185655 : Int) * 2776474201284317147470205588439841152800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082F03LogArgument / pow2z q11EdgeS005G006082F03LogK)) = N3.frac (810976185655) 1099511627776 := root129_rup_cert (810976185655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F03LogUp = N3.frac (810976185655) (1099511627776) := by simp only [q11EdgeS005G006082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (810976185655 : Int) * 1099511627776 = (810976185655 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082F03LogArgument / pow2z q11EdgeS005G006082F03LogK)) = q11EdgeS005G006082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F03LogY_exact : logCoordinate q11EdgeS005G006082F03LogDown = q11EdgeS005G006082F03LogY := by
  have hBridge1 : q11EdgeS005G006082F03LogDown = N3.frac (405488092827) (549755813888) := by simp only [q11EdgeS005G006082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((405488092827 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-144267721061 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082F03LogDown - (1 : Rat)) = N3.frac (-144267721061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((405488092827 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (955243906715 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F03LogDown + (1 : Rat)) = N3.frac (955243906715) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-144267721061 : Int) * 549755813888 * (955243906715 : Int) = (-144267721061 : Int) * 549755813888 * (955243906715 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082F03LogDown - (1 : Rat)) / (q11EdgeS005G006082F03LogDown + (1 : Rat))) = N3.frac (-144267721061) (955243906715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082F03LogDown = ((q11EdgeS005G006082F03LogDown - (1 : Rat)) / (q11EdgeS005G006082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082F03LogDown = N3.frac (-144267721061) (955243906715) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-144267721061 : Int) * 955243906715 = (-144267721061 : Int) * 955243906715 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082F03LogDown = q11EdgeS005G006082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082F03LogH0 : Rat := ((63112157068001084359621714376576544130080610039055118086295246382462823213805705425955395169605409754101354598974352554884 : Rat) / 62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875)
def q11EdgeS005G006082F03LogH1 : Rat := ((23196829476577592983989726512425745112556856334234560331826004765310492867837284197129268560580129 : Rat) / 68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875)
def q11EdgeS005G006082F03LogH2 : Rat := ((15293090955940712330082826220786845748361053934061549499342784952225608224 : Rat) / 75217838858122603712811830341062911882849957377142798336220481109944546875)
def q11EdgeS005G006082F03LogH3 : Rat := ((11988712930075141051311940103392437091209258052169 : Rat) / 82431328466952631091554340985054126995979978061875)
def q11EdgeS005G006082F03LogH4 : Rat := ((10224718712538702369694964 : Rat) / 90336601210297426587031275)
def q11EdgeS005G006082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F03LogP1 : Rat := ((20813175340134502965721 : Rat) / 912490921316135622091225)
def q11EdgeS005G006082F03LogP2 : Rat := ((433188267739182983218620456088067744501049841 : Rat) / 832639681484370011025801424091455828242222000625)
def q11EdgeS005G006082F03LogP3 : Rat := ((9016023371744745924799887804432125073552793916407871433012535500361 : Rat) / 759776150082046502149614447889524362453029872496391902386065465757015625)
def q11EdgeS005G006082F03LogP4 : Rat := ((187652075306874080539120037687058662037808876599721587135289351057797186507908351166125281 : Rat) / 693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625)
def q11EdgeS005G006082F03LogP5 : Rat := ((3905635546302094306214462068698576637487244537423815919565107436873348855122522039537502382512077519046734492601 : Rat) / 632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625)
def q11EdgeS005G006082F03LogP6 : Rat := ((81288677439847496968460240378381874233350256971412510921383777643861270833462766604387468770030598761240852441343383313395300631130321 : Rat) / 577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625)
theorem q11EdgeS005G006082F03LogH6_exact : hsum (q11EdgeS005G006082F03LogY ^ 2) 6 0 = q11EdgeS005G006082F03LogH6 := by
  have hBridge1 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge8 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082F03LogH5_exact : hsum (q11EdgeS005G006082F03LogY ^ 2) 5 1 = q11EdgeS005G006082F03LogH5 := by
  have hBridge1 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge8 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20813175340134502965721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 912490921316135622091225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH6)) = q11EdgeS005G006082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 5 0 q11EdgeS005G006082F03LogH6 q11EdgeS005G006082F03LogH5 q11EdgeS005G006082F03LogH6_exact hBridge32
theorem q11EdgeS005G006082F03LogH4_exact : hsum (q11EdgeS005G006082F03LogY ^ 2) 4 2 = q11EdgeS005G006082F03LogH4 := by
  have hBridge1 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge8 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F03LogH4 = N3.frac (10224718712538702369694964) (90336601210297426587031275) := by simp only [q11EdgeS005G006082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10037400134477491843003475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20813175340134502965721 : Int) * (1 : Int) * (10037400134477491843003475 : Int) = (20813175340134502965721 : Int) * 912490921316135622091225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH5) = N3.frac (20813175340134502965721) (10037400134477491843003475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10037400134477491843003475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (90336601210297426587031275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10037400134477491843003475 + (20813175340134502965721 : Int) * 9) * (90336601210297426587031275 : Int) = (10224718712538702369694964 : Int) * 9 * 10037400134477491843003475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH5)) = N3.frac (10224718712538702369694964) (90336601210297426587031275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90336601210297426587031275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90336601210297426587031275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10224718712538702369694964 : Int) * 90336601210297426587031275 = (10224718712538702369694964 : Int) * 90336601210297426587031275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH5)) = q11EdgeS005G006082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 4 1 q11EdgeS005G006082F03LogH5 q11EdgeS005G006082F03LogH4 q11EdgeS005G006082F03LogH5_exact hBridge32
theorem q11EdgeS005G006082F03LogH3_exact : hsum (q11EdgeS005G006082F03LogY ^ 2) 3 3 = q11EdgeS005G006082F03LogH3 := by
  have hBridge1 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge8 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F03LogH3 = N3.frac (11988712930075141051311940103392437091209258052169) (82431328466952631091554340985054126995979978061875) := by simp only [q11EdgeS005G006082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F03LogH4 = N3.frac (10224718712538702369694964) (90336601210297426587031275) := by simp only [q11EdgeS005G006082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90336601210297426587031275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (82431328466952631091554340985054126995979978061875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20813175340134502965721 : Int) * (10224718712538702369694964 : Int) * (82431328466952631091554340985054126995979978061875 : Int) = (212808863367622323947034248384704663212118329044 : Int) * 912490921316135622091225 * 90336601210297426587031275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH4) = N3.frac (212808863367622323947034248384704663212118329044) (82431328466952631091554340985054126995979978061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82431328466952631091554340985054126995979978061875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (82431328466952631091554340985054126995979978061875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 82431328466952631091554340985054126995979978061875 + (212808863367622323947034248384704663212118329044 : Int) * 7) * (82431328466952631091554340985054126995979978061875 : Int) = (11988712930075141051311940103392437091209258052169 : Int) * 7 * 82431328466952631091554340985054126995979978061875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH4)) = N3.frac (11988712930075141051311940103392437091209258052169) (82431328466952631091554340985054126995979978061875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82431328466952631091554340985054126995979978061875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82431328466952631091554340985054126995979978061875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11988712930075141051311940103392437091209258052169 : Int) * 82431328466952631091554340985054126995979978061875 = (11988712930075141051311940103392437091209258052169 : Int) * 82431328466952631091554340985054126995979978061875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH4)) = q11EdgeS005G006082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 3 2 q11EdgeS005G006082F03LogH4 q11EdgeS005G006082F03LogH3 q11EdgeS005G006082F03LogH4_exact hBridge32
theorem q11EdgeS005G006082F03LogH2_exact : hsum (q11EdgeS005G006082F03LogY ^ 2) 2 4 = q11EdgeS005G006082F03LogH2 := by
  have hBridge1 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge8 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F03LogH2 = N3.frac (15293090955940712330082826220786845748361053934061549499342784952225608224) (75217838858122603712811830341062911882849957377142798336220481109944546875) := by simp only [q11EdgeS005G006082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F03LogH3 = N3.frac (11988712930075141051311940103392437091209258052169) (82431328466952631091554340985054126995979978061875) := by simp only [q11EdgeS005G006082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (82431328466952631091554340985054126995979978061875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (75217838858122603712811830341062911882849957377142798336220481109944546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20813175340134502965721 : Int) * (11988712930075141051311940103392437091209258052169 : Int) * (75217838858122603712811830341062911882849957377142798336220481109944546875 : Int) = (249523184316191587520460152574263371791062458632989832098688730236698849 : Int) * 912490921316135622091225 * 82431328466952631091554340985054126995979978061875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH3) = N3.frac (249523184316191587520460152574263371791062458632989832098688730236698849) (75217838858122603712811830341062911882849957377142798336220481109944546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75217838858122603712811830341062911882849957377142798336220481109944546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (75217838858122603712811830341062911882849957377142798336220481109944546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 75217838858122603712811830341062911882849957377142798336220481109944546875 + (249523184316191587520460152574263371791062458632989832098688730236698849 : Int) * 5) * (75217838858122603712811830341062911882849957377142798336220481109944546875 : Int) = (15293090955940712330082826220786845748361053934061549499342784952225608224 : Int) * 5 * 75217838858122603712811830341062911882849957377142798336220481109944546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH3)) = N3.frac (15293090955940712330082826220786845748361053934061549499342784952225608224) (75217838858122603712811830341062911882849957377142798336220481109944546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75217838858122603712811830341062911882849957377142798336220481109944546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (75217838858122603712811830341062911882849957377142798336220481109944546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15293090955940712330082826220786845748361053934061549499342784952225608224 : Int) * 75217838858122603712811830341062911882849957377142798336220481109944546875 = (15293090955940712330082826220786845748361053934061549499342784952225608224 : Int) * 75217838858122603712811830341062911882849957377142798336220481109944546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH3)) = q11EdgeS005G006082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 2 3 q11EdgeS005G006082F03LogH3 q11EdgeS005G006082F03LogH2 q11EdgeS005G006082F03LogH3_exact hBridge32
theorem q11EdgeS005G006082F03LogH1_exact : hsum (q11EdgeS005G006082F03LogY ^ 2) 1 5 = q11EdgeS005G006082F03LogH1 := by
  have hBridge1 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge8 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F03LogH1 = N3.frac (23196829476577592983989726512425745112556856334234560331826004765310492867837284197129268560580129) (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875) := by simp only [q11EdgeS005G006082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F03LogH2 = N3.frac (15293090955940712330082826220786845748361053934061549499342784952225608224) (75217838858122603712811830341062911882849957377142798336220481109944546875) := by simp only [q11EdgeS005G006082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (75217838858122603712811830341062911882849957377142798336220481109944546875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20813175340134502965721 : Int) * (15293090955940712330082826220786845748361053934061549499342784952225608224 : Int) * (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 : Int) = (318297783558619226459128847607827625738437426248159349511135110761199354520715871765611047689504 : Int) * 912490921316135622091225 * 75217838858122603712811830341062911882849957377142798336220481109944546875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH2) = N3.frac (318297783558619226459128847607827625738437426248159349511135110761199354520715871765611047689504) (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 + (318297783558619226459128847607827625738437426248159349511135110761199354520715871765611047689504 : Int) * 3) * (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 : Int) = (23196829476577592983989726512425745112556856334234560331826004765310492867837284197129268560580129 : Int) * 3 * 68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH2)) = N3.frac (23196829476577592983989726512425745112556856334234560331826004765310492867837284197129268560580129) (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23196829476577592983989726512425745112556856334234560331826004765310492867837284197129268560580129 : Int) * 68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 = (23196829476577592983989726512425745112556856334234560331826004765310492867837284197129268560580129 : Int) * 68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH2)) = q11EdgeS005G006082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 1 4 q11EdgeS005G006082F03LogH2 q11EdgeS005G006082F03LogH1 q11EdgeS005G006082F03LogH2_exact hBridge32
theorem q11EdgeS005G006082F03LogH0_exact : hsum (q11EdgeS005G006082F03LogY ^ 2) 0 6 = q11EdgeS005G006082F03LogH0 := by
  have hBridge1 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge8 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F03LogH0 = N3.frac (63112157068001084359621714376576544130080610039055118086295246382462823213805705425955395169605409754101354598974352554884) (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875) := by simp only [q11EdgeS005G006082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F03LogH1 = N3.frac (23196829476577592983989726512425745112556856334234560331826004765310492867837284197129268560580129) (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875) := by simp only [q11EdgeS005G006082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20813175340134502965721 : Int) * (23196829476577592983989726512425745112556856334234560331826004765310492867837284197129268560580129 : Int) * (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 : Int) = (482799679231209908250855989023285982044710851479045667008290292339167937104401782456386924417075850012628372102760758009 : Int) * 912490921316135622091225 * 68635595079056921272591792994453752460455256723959202946944608963647880539949704976090972538671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH1) = N3.frac (482799679231209908250855989023285982044710851479045667008290292339167937104401782456386924417075850012628372102760758009) (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 + (482799679231209908250855989023285982044710851479045667008290292339167937104401782456386924417075850012628372102760758009 : Int) * 1) * (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 : Int) = (63112157068001084359621714376576544130080610039055118086295246382462823213805705425955395169605409754101354598974352554884 : Int) * 1 * 62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH1)) = N3.frac (63112157068001084359621714376576544130080610039055118086295246382462823213805705425955395169605409754101354598974352554884) (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63112157068001084359621714376576544130080610039055118086295246382462823213805705425955395169605409754101354598974352554884 : Int) * 62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 = (63112157068001084359621714376576544130080610039055118086295246382462823213805705425955395169605409754101354598974352554884 : Int) * 62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F03LogY ^ 2) * q11EdgeS005G006082F03LogH1)) = q11EdgeS005G006082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 0 5 q11EdgeS005G006082F03LogH1 q11EdgeS005G006082F03LogH0 q11EdgeS005G006082F03LogH1_exact hBridge32
theorem q11EdgeS005G006082F03LogP0_exact : (q11EdgeS005G006082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F03LogP0 := by
  have hBridge1 : q11EdgeS005G006082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082F03LogP1_exact : (q11EdgeS005G006082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F03LogP1 := by
  have hBridge1 : q11EdgeS005G006082F03LogP1 = N3.frac (20813175340134502965721) (912490921316135622091225) := by simp only [q11EdgeS005G006082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge10 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (20813175340134502965721 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 1 * 912490921316135622091225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F03LogP0 * (q11EdgeS005G006082F03LogY ^ 2)) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20813175340134502965721 : Int) * 912490921316135622091225 = (20813175340134502965721 : Int) * 912490921316135622091225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F03LogP0 * (q11EdgeS005G006082F03LogY ^ 2)) = q11EdgeS005G006082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 0 q11EdgeS005G006082F03LogP0 q11EdgeS005G006082F03LogP1 q11EdgeS005G006082F03LogP0_exact hBridge19
theorem q11EdgeS005G006082F03LogP2_exact : (q11EdgeS005G006082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F03LogP2 := by
  have hBridge1 : q11EdgeS005G006082F03LogP2 = N3.frac (433188267739182983218620456088067744501049841) (832639681484370011025801424091455828242222000625) := by simp only [q11EdgeS005G006082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F03LogP1 = N3.frac (20813175340134502965721) (912490921316135622091225) := by simp only [q11EdgeS005G006082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge10 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge9.trans hBridge8
  have hInt11 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (832639681484370011025801424091455828242222000625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20813175340134502965721 : Int) * (20813175340134502965721 : Int) * (832639681484370011025801424091455828242222000625 : Int) = (433188267739182983218620456088067744501049841 : Int) * 912490921316135622091225 * 912490921316135622091225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F03LogP1 * (q11EdgeS005G006082F03LogY ^ 2)) = N3.frac (433188267739182983218620456088067744501049841) (832639681484370011025801424091455828242222000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (832639681484370011025801424091455828242222000625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (832639681484370011025801424091455828242222000625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (433188267739182983218620456088067744501049841 : Int) * 832639681484370011025801424091455828242222000625 = (433188267739182983218620456088067744501049841 : Int) * 832639681484370011025801424091455828242222000625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F03LogP1 * (q11EdgeS005G006082F03LogY ^ 2)) = q11EdgeS005G006082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 1 q11EdgeS005G006082F03LogP1 q11EdgeS005G006082F03LogP2 q11EdgeS005G006082F03LogP1_exact hBridge19
theorem q11EdgeS005G006082F03LogP3_exact : (q11EdgeS005G006082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F03LogP3 := by
  have hBridge1 : q11EdgeS005G006082F03LogP3 = N3.frac (9016023371744745924799887804432125073552793916407871433012535500361) (759776150082046502149614447889524362453029872496391902386065465757015625) := by simp only [q11EdgeS005G006082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F03LogP2 = N3.frac (433188267739182983218620456088067744501049841) (832639681484370011025801424091455828242222000625) := by simp only [q11EdgeS005G006082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge10 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge9.trans hBridge8
  have hInt11 : (832639681484370011025801424091455828242222000625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (759776150082046502149614447889524362453029872496391902386065465757015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (433188267739182983218620456088067744501049841 : Int) * (20813175340134502965721 : Int) * (759776150082046502149614447889524362453029872496391902386065465757015625 : Int) = (9016023371744745924799887804432125073552793916407871433012535500361 : Int) * 832639681484370011025801424091455828242222000625 * 912490921316135622091225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F03LogP2 * (q11EdgeS005G006082F03LogY ^ 2)) = N3.frac (9016023371744745924799887804432125073552793916407871433012535500361) (759776150082046502149614447889524362453029872496391902386065465757015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (759776150082046502149614447889524362453029872496391902386065465757015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (759776150082046502149614447889524362453029872496391902386065465757015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9016023371744745924799887804432125073552793916407871433012535500361 : Int) * 759776150082046502149614447889524362453029872496391902386065465757015625 = (9016023371744745924799887804432125073552793916407871433012535500361 : Int) * 759776150082046502149614447889524362453029872496391902386065465757015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F03LogP2 * (q11EdgeS005G006082F03LogY ^ 2)) = q11EdgeS005G006082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 2 q11EdgeS005G006082F03LogP2 q11EdgeS005G006082F03LogP3 q11EdgeS005G006082F03LogP2_exact hBridge19
theorem q11EdgeS005G006082F03LogP4_exact : (q11EdgeS005G006082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F03LogP4 := by
  have hBridge1 : q11EdgeS005G006082F03LogP4 = N3.frac (187652075306874080539120037687058662037808876599721587135289351057797186507908351166125281) (693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625) := by simp only [q11EdgeS005G006082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F03LogP3 = N3.frac (9016023371744745924799887804432125073552793916407871433012535500361) (759776150082046502149614447889524362453029872496391902386065465757015625) := by simp only [q11EdgeS005G006082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge10 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge9.trans hBridge8
  have hInt11 : (759776150082046502149614447889524362453029872496391902386065465757015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9016023371744745924799887804432125073552793916407871433012535500361 : Int) * (20813175340134502965721 : Int) * (693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625 : Int) = (187652075306874080539120037687058662037808876599721587135289351057797186507908351166125281 : Int) * 759776150082046502149614447889524362453029872496391902386065465757015625 * 912490921316135622091225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F03LogP3 * (q11EdgeS005G006082F03LogY ^ 2)) = N3.frac (187652075306874080539120037687058662037808876599721587135289351057797186507908351166125281) (693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (187652075306874080539120037687058662037808876599721587135289351057797186507908351166125281 : Int) * 693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625 = (187652075306874080539120037687058662037808876599721587135289351057797186507908351166125281 : Int) * 693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F03LogP3 * (q11EdgeS005G006082F03LogY ^ 2)) = q11EdgeS005G006082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 3 q11EdgeS005G006082F03LogP3 q11EdgeS005G006082F03LogP4 q11EdgeS005G006082F03LogP3_exact hBridge19
theorem q11EdgeS005G006082F03LogP5_exact : (q11EdgeS005G006082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F03LogP5 := by
  have hBridge1 : q11EdgeS005G006082F03LogP5 = N3.frac (3905635546302094306214462068698576637487244537423815919565107436873348855122522039537502382512077519046734492601) (632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625) := by simp only [q11EdgeS005G006082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F03LogP4 = N3.frac (187652075306874080539120037687058662037808876599721587135289351057797186507908351166125281) (693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625) := by simp only [q11EdgeS005G006082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge10 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge9.trans hBridge8
  have hInt11 : (693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (187652075306874080539120037687058662037808876599721587135289351057797186507908351166125281 : Int) * (20813175340134502965721 : Int) * (632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625 : Int) = (3905635546302094306214462068698576637487244537423815919565107436873348855122522039537502382512077519046734492601 : Int) * 693288839182393144167593868630845984449042997211709120676208171349978591312623282586777500390625 * 912490921316135622091225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F03LogP4 * (q11EdgeS005G006082F03LogY ^ 2)) = N3.frac (3905635546302094306214462068698576637487244537423815919565107436873348855122522039537502382512077519046734492601) (632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3905635546302094306214462068698576637487244537423815919565107436873348855122522039537502382512077519046734492601 : Int) * 632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625 = (3905635546302094306214462068698576637487244537423815919565107436873348855122522039537502382512077519046734492601 : Int) * 632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F03LogP4 * (q11EdgeS005G006082F03LogY ^ 2)) = q11EdgeS005G006082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 4 q11EdgeS005G006082F03LogP4 q11EdgeS005G006082F03LogP5 q11EdgeS005G006082F03LogP4_exact hBridge19
theorem q11EdgeS005G006082F03LogP6_exact : (q11EdgeS005G006082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F03LogP6 := by
  have hBridge1 : q11EdgeS005G006082F03LogP6 = N3.frac (81288677439847496968460240378381874233350256971412510921383777643861270833462766604387468770030598761240852441343383313395300631130321) (577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625) := by simp only [q11EdgeS005G006082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F03LogP5 = N3.frac (3905635546302094306214462068698576637487244537423815919565107436873348855122522039537502382512077519046734492601) (632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625) := by simp only [q11EdgeS005G006082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge10 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge9.trans hBridge8
  have hInt11 : (632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3905635546302094306214462068698576637487244537423815919565107436873348855122522039537502382512077519046734492601 : Int) * (20813175340134502965721 : Int) * (577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625 : Int) = (81288677439847496968460240378381874233350256971412510921383777643861270833462766604387468770030598761240852441343383313395300631130321 : Int) * 632619771603736105569402609975285435838746456440162347669565213031552073502033370136353618638265999031199254816884765625 * 912490921316135622091225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F03LogP5 * (q11EdgeS005G006082F03LogY ^ 2)) = N3.frac (81288677439847496968460240378381874233350256971412510921383777643861270833462766604387468770030598761240852441343383313395300631130321) (577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81288677439847496968460240378381874233350256971412510921383777643861270833462766604387468770030598761240852441343383313395300631130321 : Int) * 577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625 = (81288677439847496968460240378381874233350256971412510921383777643861270833462766604387468770030598761240852441343383313395300631130321 : Int) * 577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F03LogP5 * (q11EdgeS005G006082F03LogY ^ 2)) = q11EdgeS005G006082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03LogY ^ 2) 5 q11EdgeS005G006082F03LogP5 q11EdgeS005G006082F03LogP6 q11EdgeS005G006082F03LogP5_exact hBridge19
def q11EdgeS005G006082F03LogPositive : QI := ⟨((1737972305201 : Rat) / 549755813888), ((868986152625 : Rat) / 274877906944)⟩
theorem q11EdgeS005G006082F03LogPositive_exact : logPos q11EdgeS005G006082F03LogArgument q11EdgeS005G006082F03LogK = q11EdgeS005G006082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082F03LogArgument q11EdgeS005G006082F03LogK q11EdgeS005G006082F03LogDown q11EdgeS005G006082F03LogUp q11EdgeS005G006082F03LogY q11EdgeS005G006082F03LogH0 q11EdgeS005G006082F03LogP6 q11EdgeS005G006082F03LogPositive
    q11EdgeS005G006082F03LogDown_exact q11EdgeS005G006082F03LogUp_exact q11EdgeS005G006082F03LogY_exact q11EdgeS005G006082F03LogH0_exact q11EdgeS005G006082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F03LogDown = N3.frac (405488092827) (549755813888) := by simp only [q11EdgeS005G006082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F03LogUp = N3.frac (810976185655) (1099511627776) := by simp only [q11EdgeS005G006082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F03LogY = N3.frac (-144267721061) (955243906715) := by simp only [q11EdgeS005G006082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082F03LogH0 = N3.frac (63112157068001084359621714376576544130080610039055118086295246382462823213805705425955395169605409754101354598974352554884) (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875) := by simp only [q11EdgeS005G006082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F03LogP6 = N3.frac (81288677439847496968460240378381874233350256971412510921383777643861270833462766604387468770030598761240852441343383313395300631130321) (577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625) := by simp only [q11EdgeS005G006082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (405488092827 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (955243906715 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-144267721061 : Int) * 1 < (0 : Int) * 955243906715 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G006082F03LogY) = N3.frac (144267721061) (955243906715) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-144267721061) (955243906715))
  have hInt18 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-144267721061 : Int) * (63112157068001084359621714376576544130080610039055118086295246382462823213805705425955395169605409754101354598974352554884 : Int) * (59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 : Int) = (-9105047071444400047239435301158558380673826348559120092078058731995415901611877074642067139756660039841302826007081411081077605211924 : Int) * 955243906715 * 62629357388769874451370858387553258148035899187576072419286956090123655276701303643499008245188333904088726226871591796875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0) = N3.frac (-9105047071444400047239435301158558380673826348559120092078058731995415901611877074642067139756660039841302826007081411081077605211924) (59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-9105047071444400047239435301158558380673826348559120092078058731995415901611877074642067139756660039841302826007081411081077605211924 : Int) * (59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 : Int) = (-18210094142888800094478870602317116761347652697118240184156117463990831803223754149284134279513320079682605652014162822162155210423848 : Int) * 1 * 59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) = N3.frac (-18210094142888800094478870602317116761347652697118240184156117463990831803223754149284134279513320079682605652014162822162155210423848) (59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (551423904854077805679993228431787084049170250794801175306284001797319435422803449438936850992332094818265712469436159193926647137945949394952199881591796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (144267721061 : Int) * (81288677439847496968460240378381874233350256971412510921383777643861270833462766604387468770030598761240852441343383313395300631130321 : Int) * (551423904854077805679993228431787084049170250794801175306284001797319435422803449438936850992332094818265712469436159193926647137945949394952199881591796875 : Int) = (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581 : Int) * 955243906715 * 577259798233496451055133206918743579089913180503988738605920039958974212866778432229213584690949477529811989227828255725118904128853906494140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) = N3.frac (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581) (551423904854077805679993228431787084049170250794801175306284001797319435422803449438936850992332094818265712469436159193926647137945949394952199881591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (955243906715 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-144267721061 : Int) * (-144267721061 : Int) * (912490921316135622091225 : Int) = (20813175340134502965721 : Int) * 955243906715 * 955243906715 := by decide +kernel
  have hBridge37 : (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) = N3.frac (20813175340134502965721) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G006082F03LogY ^ 2) = (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogY) := pow_two q11EdgeS005G006082F03LogY
  have hBridge39 : (q11EdgeS005G006082F03LogY ^ 2) = N3.frac (20813175340134502965721) (912490921316135622091225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 912490921316135622091225 - (20813175340134502965721 : Int) * 1) * (912490921316135622091225 : Int) = (891677745976001119125504 : Int) * 1 * 912490921316135622091225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2)) = N3.frac (891677745976001119125504) (912490921316135622091225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (551423904854077805679993228431787084049170250794801175306284001797319435422803449438936850992332094818265712469436159193926647137945949394952199881591796875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (912490921316135622091225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (538846374327071760875010400562688034226283465903348274026539213117682577435397812989138402758644426847715834166370645715671490530677187373799833600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (891677745976001119125504 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581 : Int) * 912490921316135622091225 * (538846374327071760875010400562688034226283465903348274026539213117682577435397812989138402758644426847715834166370645715671490530677187373799833600000000000 : Int) = (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581 : Int) * 551423904854077805679993228431787084049170250794801175306284001797319435422803449438936850992332094818265712469436159193926647137945949394952199881591796875 * (891677745976001119125504 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))) = N3.frac (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581) (538846374327071760875010400562688034226283465903348274026539213117682577435397812989138402758644426847715834166370645715671490530677187373799833600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (538846374327071760875010400562688034226283465903348274026539213117682577435397812989138402758644426847715834166370645715671490530677187373799833600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (269423187163535880437505200281344017113141732951674137013269606558841288717698906494569201379322213423857917083185322857835745265338593686899916800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581 : Int) * (269423187163535880437505200281344017113141732951674137013269606558841288717698906494569201379322213423857917083185322857835745265338593686899916800000000000 : Int) = (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581 : Int) * 1 * 538846374327071760875010400562688034226283465903348274026539213117682577435397812989138402758644426847715834166370645715671490530677187373799833600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2)))) = N3.frac (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581) (269423187163535880437505200281344017113141732951674137013269606558841288717698906494569201379322213423857917083185322857835745265338593686899916800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G006082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G006082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G006082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G006082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((810976185655 : Int) * 549755813888 - (405488092827 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G006082F03LogUp - q11EdgeS005G006082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (810976185654 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (405488092827 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (810976185654 : Int) = (1 : Int) * 1099511627776 * (405488092827 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082F03LogUp - q11EdgeS005G006082F03LogDown) / q11EdgeS005G006082F03LogDown) = N3.frac (1) (810976185654) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (269423187163535880437505200281344017113141732951674137013269606558841288717698906494569201379322213423857917083185322857835745265338593686899916800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1778193035279336810887534321856870512946735437481049304287579403288352505536812782864156729103526608597462252749023130861715918751234718333539450880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-18210094142888800094478870602317116761347652697118240184156117463990831803223754149284134279513320079682605652014162822162155210423848 : Int) * 269423187163535880437505200281344017113141732951674137013269606558841288717698906494569201379322213423857917083185322857835745265338593686899916800000000000 - (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581 : Int) * 59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625) * (1778193035279336810887534321856870512946735437481049304287579403288352505536812782864156729103526608597462252749023130861715918751234718333539450880000000000 : Int) = (-541251190055462570027274871470521371000123016688197790375467039373118216646005310494445924899848011810226289155031129686101542727287248647474140921402998481 : Int) * 59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 * 269423187163535880437505200281344017113141732951674137013269606558841288717698906494569201379322213423857917083185322857835745265338593686899916800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))))) = N3.frac (-541251190055462570027274871470521371000123016688197790375467039373118216646005310494445924899848011810226289155031129686101542727287248647474140921402998481) (1778193035279336810887534321856870512946735437481049304287579403288352505536812782864156729103526608597462252749023130861715918751234718333539450880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G006082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1778193035279336810887534321856870512946735437481049304287579403288352505536812782864156729103526608597462252749023130861715918751234718333539450880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-541251190055462570027274871470521371000123016688197790375467039373118216646005310494445924899848011810226289155031129686101542727287248647474140921402998481 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1778193035279336810887534321856870512946735437481049304287579403288352505536812782864156729103526608597462252749023130861715918751234718333539450880000000000) * (17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 : Int) = (54897424359575740140335712190096499302466366245980436992830526186714934397159564234195860071339593242134097348409426684124934880513848572568696202148755328885638327 : Int) * 1778193035279336810887534321856870512946735437481049304287579403288352505536812782864156729103526608597462252749023130861715918751234718333539450880000000000 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))))) + ((q11EdgeS005G006082F03LogK : Rat) * L2.lo)) = N3.frac (54897424359575740140335712190096499302466366245980436992830526186714934397159564234195860071339593242134097348409426684124934880513848572568696202148755328885638327) (17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (269423187163535880437505200281344017113141732951674137013269606558841288717698906494569201379322213423857917083185322857835745265338593686899916800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-18210094142888800094478870602317116761347652697118240184156117463990831803223754149284134279513320079682605652014162822162155210423848 : Int) * 269423187163535880437505200281344017113141732951674137013269606558841288717698906494569201379322213423857917083185322857835745265338593686899916800000000000 + (11727332242309522299024865073577405326435358096264410776771810933255025619582981397211117483278623178521507438245588087974915176280146403167390581 : Int) * 59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625) * (8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000 : Int) = (-2706255949503308922143945885616965760144506331896255317523884085598651561635194861579752852283306305154742315992736157506298899830091841602881041997967214059 : Int) * 59826312027098485939027566053429399843456718144008062009055433450170382093952077610549456248361700679483602952944900760697621728515625 * 269423187163535880437505200281344017113141732951674137013269606558841288717698906494569201379322213423857917083185322857835745265338593686899916800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))))) = N3.frac (-2706255949503308922143945885616965760144506331896255317523884085598651561635194861579752852283306305154742315992736157506298899830091841602881041997967214059) (8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (810976185654 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2706255949503308922143945885616965760144506331896255317523884085598651561635194861579752852283306305154742315992736157506298899830091841602881041997967214059 : Int) * 810976185654 + (1 : Int) * 8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000) * (8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000 : Int) = (-2706255949492345634523820895200784885638182745294759674899030562625244280887692515479641996913554252283177671384850373917983278468719604484205688397967214059 : Int) * 8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000 * 810976185654 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))))) + ((q11EdgeS005G006082F03LogUp - q11EdgeS005G006082F03LogDown) / q11EdgeS005G006082F03LogDown)) = N3.frac (-2706255949492345634523820895200784885638182745294759674899030562625244280887692515479641996913554252283177671384850373917983278468719604484205688397967214059) (8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G006082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2706255949492345634523820895200784885638182745294759674899030562625244280887692515479641996913554252283177671384850373917983278468719604484205688397967214059 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000) * (17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 : Int) = (54897424361108879233415806502662525454096484793231708554943754741748866106045352363248196868652300520141045966803749808592632129510806027695078847027326903698799433 : Int) * 8890965176396684054437671609284352564733677187405246521437897016441762527684063914320783645517633042987311263745115654308579593756173591667697254400000000000 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))))) + ((q11EdgeS005G006082F03LogUp - q11EdgeS005G006082F03LogDown) / q11EdgeS005G006082F03LogDown)) + ((q11EdgeS005G006082F03LogK : Rat) * L2.hi)) = N3.frac (54897424361108879233415806502662525454096484793231708554943754741748866106045352363248196868652300520141045966803749808592632129510806027695078847027326903698799433) (17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3475944610402 : Int) * 17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 ≤ (54897424359575740140335712190096499302466366245980436992830526186714934397159564234195860071339593242134097348409426684124934880513848572568696202148755328885638327 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (54897424359575740140335712190096499302466366245980436992830526186714934397159564234195860071339593242134097348409426684124934880513848572568696202148755328885638327 : Int) * 1099511627776 < ((3475944610402 : Int)+1) * 17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))))) + ((q11EdgeS005G006082F03LogK : Rat) * L2.lo))) = N3.frac (3475944610402) 1099511627776 := root129_rdn_cert (3475944610402 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3475944610500 : Int)-1) * 17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 < (54897424361108879233415806502662525454096484793231708554943754741748866106045352363248196868652300520141045966803749808592632129510806027695078847027326903698799433 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (54897424361108879233415806502662525454096484793231708554943754741748866106045352363248196868652300520141045966803749808592632129510806027695078847027326903698799433 : Int) * 1099511627776 ≤ (3475944610500 : Int) * 17365166360149773543823577361883501102995463256650872112183392610237817436882937332657780557651627037084592312002179012321444519055026546225971200000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))))) + ((q11EdgeS005G006082F03LogUp - q11EdgeS005G006082F03LogDown) / q11EdgeS005G006082F03LogDown)) + ((q11EdgeS005G006082F03LogK : Rat) * L2.hi))) = N3.frac (3475944610500) 1099511627776 := root129_rup_cert (3475944610500 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G006082F03LogPositive.lo = N3.frac (1737972305201) (549755813888) := by simp only [q11EdgeS005G006082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G006082F03LogPositive.hi = N3.frac (868986152625) (274877906944) := by simp only [q11EdgeS005G006082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3475944610402 : Int) * 549755813888 = (1737972305201 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))))) + ((q11EdgeS005G006082F03LogK : Rat) * L2.lo))) = q11EdgeS005G006082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3475944610500 : Int) * 274877906944 = (868986152625 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G006082F03LogY * q11EdgeS005G006082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F03LogY) * q11EdgeS005G006082F03LogP6) / ((1 : Rat) - (q11EdgeS005G006082F03LogY ^ 2))))) + ((q11EdgeS005G006082F03LogUp - q11EdgeS005G006082F03LogDown) / q11EdgeS005G006082F03LogDown)) + ((q11EdgeS005G006082F03LogK : Rat) * L2.hi))) = q11EdgeS005G006082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G006082F03LogValue : QI := ⟨((1737972305201 : Rat) / 549755813888), ((868986152625 : Rat) / 274877906944)⟩
theorem q11EdgeS005G006082F03LogValue_exact : logI q11EdgeS005G006082F03LogArgument = q11EdgeS005G006082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082F03LogArgument q11EdgeS005G006082F03LogK q11EdgeS005G006082F03LogPositive q11EdgeS005G006082F03LogValue q11EdgeS005G006082F03LogK_exact q11EdgeS005G006082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F03LogArgument = N3.frac (2047867799160065033155562449737057233992090441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (2047867799160065033155562449737057233992090441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F03LogPositive.lo = N3.frac (1737972305201) (549755813888) := by simp only [q11EdgeS005G006082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082F03LogPositive.hi = N3.frac (868986152625) (274877906944) := by simp only [q11EdgeS005G006082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082F03LogValue.lo = N3.frac (1737972305201) (549755813888) := by simp only [q11EdgeS005G006082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082F03LogValue.hi = N3.frac (868986152625) (274877906944) := by simp only [q11EdgeS005G006082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1737972305201 : Int) * 549755813888 = (1737972305201 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082F03LogPositive.lo = q11EdgeS005G006082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (868986152625 : Int) * 274877906944 = (868986152625 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082F03LogPositive.hi = q11EdgeS005G006082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082F03AtanMagnitude : Rat := ((43985594723607570645021 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082F03AtanReduced : Rat := ((10636505815850000000000 : Rat) / 43985594723607570645021)
def q11EdgeS005G006082F03AtanRatio : Rat := ((-1439571460207570645021 : Rat) / 186578884710280282580084)
def q11EdgeS005G006082F03AtanDown : Rat := ((-4241706027 : Rat) / 549755813888)
def q11EdgeS005G006082F03AtanUp : Rat := ((-8483412053 : Rat) / 1099511627776)
def q11EdgeS005G006082F03AtanIndex : Nat := 1
theorem q11EdgeS005G006082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082F03AtanArgument = q11EdgeS005G006082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082F03AtanArgument = N3.frac (43985594723607570645021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (43985594723607570645021 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082F03AtanMagnitude = N3.frac (43985594723607570645021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (43985594723607570645021 : Int) * 10636505815850000000000 = (43985594723607570645021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082F03AtanArgument = q11EdgeS005G006082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082F03AtanMagnitude = q11EdgeS005G006082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G006082F03AtanMagnitude = N3.frac (43985594723607570645021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 10636505815850000000000 < (43985594723607570645021 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 10636505815850000000000 * (43985594723607570645021 : Int) = (10636505815850000000000 : Int) * 1 * (43985594723607570645021 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G006082F03AtanMagnitude) = N3.frac (10636505815850000000000) (43985594723607570645021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G006082F03AtanReduced = N3.frac (10636505815850000000000) (43985594723607570645021) := by simp only [q11EdgeS005G006082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (10636505815850000000000 : Int) * 43985594723607570645021 = (10636505815850000000000 : Int) * 43985594723607570645021 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G006082F03AtanMagnitude) = q11EdgeS005G006082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G006082F03AtanIndex_exact : atIdx q11EdgeS005G006082F03AtanReduced = q11EdgeS005G006082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G006082F03AtanReduced = N3.frac (10636505815850000000000) (43985594723607570645021) := by simp only [q11EdgeS005G006082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (43985594723607570645021 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 43985594723607570645021 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (43985594723607570645021 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (10636505815850000000000 : Int) * 8 < (3 : Int) * 43985594723607570645021 := by decide +kernel
  have hBridge25 : q11EdgeS005G006082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G006082F03AtanIndex]
theorem q11EdgeS005G006082F03AtanRatio_exact : (q11EdgeS005G006082F03AtanReduced - (q11EdgeS005G006082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082F03AtanReduced * ((q11EdgeS005G006082F03AtanIndex : Rat) / 4)) = q11EdgeS005G006082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G006082F03AtanReduced = N3.frac (10636505815850000000000) (43985594723607570645021) := by simp only [q11EdgeS005G006082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G006082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G006082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175942378894430282580084 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10636505815850000000000 : Int) * 4 - (1 : Int) * 43985594723607570645021) * (175942378894430282580084 : Int) = (-1439571460207570645021 : Int) * 43985594723607570645021 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082F03AtanReduced - ((q11EdgeS005G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1439571460207570645021) (175942378894430282580084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10636505815850000000000 : Int) * (1 : Int) * (43985594723607570645021 : Int) = (2659126453962500000000 : Int) * 43985594723607570645021 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F03AtanReduced * ((q11EdgeS005G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2659126453962500000000) (43985594723607570645021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 43985594723607570645021 + (2659126453962500000000 : Int) * 1) * (43985594723607570645021 : Int) = (46644721177570070645021 : Int) * 1 * 43985594723607570645021 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082F03AtanReduced * ((q11EdgeS005G006082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (46644721177570070645021) (43985594723607570645021) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (175942378894430282580084 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (43985594723607570645021 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (186578884710280282580084 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46644721177570070645021 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1439571460207570645021 : Int) * 43985594723607570645021 * (186578884710280282580084 : Int) = (-1439571460207570645021 : Int) * 175942378894430282580084 * (46644721177570070645021 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082F03AtanReduced - ((q11EdgeS005G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F03AtanReduced * ((q11EdgeS005G006082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1439571460207570645021) (186578884710280282580084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082F03AtanRatio = N3.frac (-1439571460207570645021) (186578884710280282580084) := by simp only [q11EdgeS005G006082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (186578884710280282580084 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (186578884710280282580084 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1439571460207570645021 : Int) * 186578884710280282580084 = (-1439571460207570645021 : Int) * 186578884710280282580084 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082F03AtanReduced - ((q11EdgeS005G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F03AtanReduced * ((q11EdgeS005G006082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082F03AtanDown_exact : rdn q11EdgeS005G006082F03AtanRatio = q11EdgeS005G006082F03AtanDown := by
  have hBridge1 : q11EdgeS005G006082F03AtanRatio = N3.frac (-1439571460207570645021) (186578884710280282580084) := by simp only [q11EdgeS005G006082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (186578884710280282580084 : Nat) := by decide +kernel
  have hInt3 : (-8483412054 : Int) * 186578884710280282580084 ≤ (-1439571460207570645021 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1439571460207570645021 : Int) * 1099511627776 < ((-8483412054 : Int)+1) * 186578884710280282580084 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082F03AtanRatio) = N3.frac (-8483412054) 1099511627776 := root129_rdn_cert (-8483412054 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-8483412054 : Int) * 549755813888 = (-4241706027 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082F03AtanRatio) = q11EdgeS005G006082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082F03AtanUp_exact : rup q11EdgeS005G006082F03AtanRatio = q11EdgeS005G006082F03AtanUp := by
  have hBridge1 : q11EdgeS005G006082F03AtanRatio = N3.frac (-1439571460207570645021) (186578884710280282580084) := by simp only [q11EdgeS005G006082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (186578884710280282580084 : Nat) := by decide +kernel
  have hInt3 : ((-8483412053 : Int)-1) * 186578884710280282580084 < (-1439571460207570645021 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1439571460207570645021 : Int) * 1099511627776 ≤ (-8483412053 : Int) * 186578884710280282580084 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082F03AtanRatio) = N3.frac (-8483412053) 1099511627776 := root129_rup_cert (-8483412053 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F03AtanUp = N3.frac (-8483412053) (1099511627776) := by simp only [q11EdgeS005G006082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-8483412053 : Int) * 1099511627776 = (-8483412053 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082F03AtanRatio) = q11EdgeS005G006082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082F03AtanH0 : Rat := ((970846167912966525442697859035529676668258487173220221125144634349315695426194525333809928731394335084958934157776823573 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G006082F03AtanH1 : Rat := ((3212209518845085852496849273303770605672858191180769300268686926343486127866271127015192390567369 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G006082F03AtanH2 : Rat := ((2125647488422241111149983218661923504647428143633127668366391651923894693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G006082F03AtanH3 : Rat := ((1004735854791953250872932718776561037676112714455 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G006082F03AtanH4 : Rat := ((3324384075310054837319423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G006082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F03AtanP1 : Rat := ((17992070019488124729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G006082F03AtanP2 : Rat := ((323714583586163408965585065453061323441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G006082F03AtanP3 : Rat := ((5824295454211693267070882721083219669652000836104019472489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G006082F03AtanP4 : Rat := ((104791131626363176349893203638486635074356377594326413948792580128110416080481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G006082F03AtanP5 : Rat := ((1885409377642922757937245217747247930658499319752115718570506634918926794335482373330501030314649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G006082F03AtanP6 : Rat := ((33922417537950994382131514295667436633879997925092426503911739796069270090581714515558518834339034052264889827855121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G006082F03AtanH6_exact : hsum (-q11EdgeS005G006082F03AtanDown ^ 2) 6 0 = q11EdgeS005G006082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge8 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (-17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082F03AtanH5_exact : hsum (-q11EdgeS005G006082F03AtanDown ^ 2) 5 1 = q11EdgeS005G006082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge8 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (-17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-17992070019488124729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH6)) = q11EdgeS005G006082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F03AtanDown ^ 2) 5 0 q11EdgeS005G006082F03AtanH6 q11EdgeS005G006082F03AtanH5 q11EdgeS005G006082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0acafaef30fb7b44 : q11EdgeS005G006082F03AtanH4 = N3.frac (3324384075310054837319423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanH4_exact : hsum (-q11EdgeS005G006082F03AtanDown ^ 2) 4 2 = q11EdgeS005G006082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge8 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (-17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F03AtanH4 = N3.frac (3324384075310054837319423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0acafaef30fb7b44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17992070019488124729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-17992070019488124729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH5) = N3.frac (-17992070019488124729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-17992070019488124729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324384075310054837319423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH5)) = N3.frac (3324384075310054837319423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324384075310054837319423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324384075310054837319423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH5)) = q11EdgeS005G006082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F03AtanDown ^ 2) 4 1 q11EdgeS005G006082F03AtanH5 q11EdgeS005G006082F03AtanH4 q11EdgeS005G006082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b3e67f54344cfab : q11EdgeS005G006082F03AtanH3 = N3.frac (1004735854791953250872932718776561037676112714455) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanH3_exact : hsum (-q11EdgeS005G006082F03AtanDown ^ 2) 3 3 = q11EdgeS005G006082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge8 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (-17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F03AtanH3 = N3.frac (1004735854791953250872932718776561037676112714455) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b3e67f54344cfab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F03AtanH4 = N3.frac (3324384075310054837319423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0acafaef30fb7b44
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17992070019488124729 : Int) * (3324384075310054837319423 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-6645839006072198871514816554791191048701263 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH4) = N3.frac (-6645839006072198871514816554791191048701263) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-6645839006072198871514816554791191048701263 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004735854791953250872932718776561037676112714455 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH4)) = N3.frac (1004735854791953250872932718776561037676112714455) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004735854791953250872932718776561037676112714455 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004735854791953250872932718776561037676112714455 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH4)) = q11EdgeS005G006082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F03AtanDown ^ 2) 3 2 q11EdgeS005G006082F03AtanH4 q11EdgeS005G006082F03AtanH3 q11EdgeS005G006082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2fc4edaca16fd9ae : q11EdgeS005G006082F03AtanH2 = N3.frac (2125647488422241111149983218661923504647428143633127668366391651923894693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanH2_exact : hsum (-q11EdgeS005G006082F03AtanDown ^ 2) 2 4 = q11EdgeS005G006082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge8 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (-17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F03AtanH2 = N3.frac (2125647488422241111149983218661923504647428143633127668366391651923894693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2fc4edaca16fd9ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F03AtanH3 = N3.frac (1004735854791953250872932718776561037676112714455) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b3e67f54344cfab
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17992070019488124729 : Int) * (1004735854791953250872932718776561037676112714455 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-18077277850507075984317383880066941502683959070278124733161801257695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH3) = N3.frac (-18077277850507075984317383880066941502683959070278124733161801257695) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-18077277850507075984317383880066941502683959070278124733161801257695 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125647488422241111149983218661923504647428143633127668366391651923894693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH3)) = N3.frac (2125647488422241111149983218661923504647428143633127668366391651923894693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125647488422241111149983218661923504647428143633127668366391651923894693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125647488422241111149983218661923504647428143633127668366391651923894693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH3)) = q11EdgeS005G006082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F03AtanDown ^ 2) 2 3 q11EdgeS005G006082F03AtanH3 q11EdgeS005G006082F03AtanH2 q11EdgeS005G006082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3460c0b5e855780e : q11EdgeS005G006082F03AtanH1 = N3.frac (3212209518845085852496849273303770605672858191180769300268686926343486127866271127015192390567369) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanH1_exact : hsum (-q11EdgeS005G006082F03AtanDown ^ 2) 1 5 = q11EdgeS005G006082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge8 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (-17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F03AtanH1 = N3.frac (3212209518845085852496849273303770605672858191180769300268686926343486127866271127015192390567369) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3460c0b5e855780e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F03AtanH2 = N3.frac (2125647488422241111149983218661923504647428143633127668366391651923894693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2fc4edaca16fd9ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17992070019488124729 : Int) * (2125647488422241111149983218661923504647428143633127668366391651923894693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-38244798448442035012946496760793059621802298221843178160372223466335536173441722592645163197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH2) = N3.frac (-38244798448442035012946496760793059621802298221843178160372223466335536173441722592645163197) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-38244798448442035012946496760793059621802298221843178160372223466335536173441722592645163197 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212209518845085852496849273303770605672858191180769300268686926343486127866271127015192390567369 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH2)) = N3.frac (3212209518845085852496849273303770605672858191180769300268686926343486127866271127015192390567369) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212209518845085852496849273303770605672858191180769300268686926343486127866271127015192390567369 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212209518845085852496849273303770605672858191180769300268686926343486127866271127015192390567369 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH2)) = q11EdgeS005G006082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F03AtanDown ^ 2) 1 4 q11EdgeS005G006082F03AtanH2 q11EdgeS005G006082F03AtanH1 q11EdgeS005G006082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_587a6ed3f768ead2 : q11EdgeS005G006082F03AtanH0 = N3.frac (970846167912966525442697859035529676668258487173220221125144634349315695426194525333809928731394335084958934157776823573) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanH0_exact : hsum (-q11EdgeS005G006082F03AtanDown ^ 2) 0 6 = q11EdgeS005G006082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge8 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (-17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F03AtanH0 = N3.frac (970846167912966525442697859035529676668258487173220221125144634349315695426194525333809928731394335084958934157776823573) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_587a6ed3f768ead2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F03AtanH1 = N3.frac (3212209518845085852496849273303770605672858191180769300268686926343486127866271127015192390567369) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3460c0b5e855780e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17992070019488124729 : Int) * (3212209518845085852496849273303770605672858191180769300268686926343486127866271127015192390567369 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-19264766193442347857689032008967488906288451048384773101315131298889023496744131437591788969986304516379523383122667 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH1) = N3.frac (-19264766193442347857689032008967488906288451048384773101315131298889023496744131437591788969986304516379523383122667) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-19264766193442347857689032008967488906288451048384773101315131298889023496744131437591788969986304516379523383122667 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970846167912966525442697859035529676668258487173220221125144634349315695426194525333809928731394335084958934157776823573 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH1)) = N3.frac (970846167912966525442697859035529676668258487173220221125144634349315695426194525333809928731394335084958934157776823573) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970846167912966525442697859035529676668258487173220221125144634349315695426194525333809928731394335084958934157776823573 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970846167912966525442697859035529676668258487173220221125144634349315695426194525333809928731394335084958934157776823573 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F03AtanDown ^ 2)) * q11EdgeS005G006082F03AtanH1)) = q11EdgeS005G006082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F03AtanDown ^ 2) 0 5 q11EdgeS005G006082F03AtanH1 q11EdgeS005G006082F03AtanH0 q11EdgeS005G006082F03AtanH1_exact hBridge33
theorem q11EdgeS005G006082F03AtanP0_exact : (q11EdgeS005G006082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G006082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2d6341847746fdb6 : q11EdgeS005G006082F03AtanP1 = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanP1_exact : (q11EdgeS005G006082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G006082F03AtanP1 = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2d6341847746fdb6
  have hBridge2 : q11EdgeS005G006082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge10 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17992070019488124729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F03AtanP0 * (q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17992070019488124729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (17992070019488124729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F03AtanP0 * (q11EdgeS005G006082F03AtanDown ^ 2)) = q11EdgeS005G006082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03AtanDown ^ 2) 0 q11EdgeS005G006082F03AtanP0 q11EdgeS005G006082F03AtanP1 q11EdgeS005G006082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cc0671a52773db27 : q11EdgeS005G006082F03AtanP2 = N3.frac (323714583586163408965585065453061323441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanP2_exact : (q11EdgeS005G006082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G006082F03AtanP2 = N3.frac (323714583586163408965585065453061323441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cc0671a52773db27
  have hBridge2 : q11EdgeS005G006082F03AtanP1 = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2d6341847746fdb6
  have hBridge3 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge10 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17992070019488124729 : Int) * (17992070019488124729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (323714583586163408965585065453061323441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F03AtanP1 * (q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (323714583586163408965585065453061323441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323714583586163408965585065453061323441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (323714583586163408965585065453061323441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F03AtanP1 * (q11EdgeS005G006082F03AtanDown ^ 2)) = q11EdgeS005G006082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03AtanDown ^ 2) 1 q11EdgeS005G006082F03AtanP1 q11EdgeS005G006082F03AtanP2 q11EdgeS005G006082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0cb7b4bc3afeab3b : q11EdgeS005G006082F03AtanP3 = N3.frac (5824295454211693267070882721083219669652000836104019472489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanP3_exact : (q11EdgeS005G006082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G006082F03AtanP3 = N3.frac (5824295454211693267070882721083219669652000836104019472489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0cb7b4bc3afeab3b
  have hBridge2 : q11EdgeS005G006082F03AtanP2 = N3.frac (323714583586163408965585065453061323441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cc0671a52773db27
  have hBridge3 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge10 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323714583586163408965585065453061323441 : Int) * (17992070019488124729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5824295454211693267070882721083219669652000836104019472489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F03AtanP2 * (q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (5824295454211693267070882721083219669652000836104019472489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5824295454211693267070882721083219669652000836104019472489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5824295454211693267070882721083219669652000836104019472489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F03AtanP2 * (q11EdgeS005G006082F03AtanDown ^ 2)) = q11EdgeS005G006082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03AtanDown ^ 2) 2 q11EdgeS005G006082F03AtanP2 q11EdgeS005G006082F03AtanP3 q11EdgeS005G006082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ae943d4767def3d : q11EdgeS005G006082F03AtanP4 = N3.frac (104791131626363176349893203638486635074356377594326413948792580128110416080481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanP4_exact : (q11EdgeS005G006082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G006082F03AtanP4 = N3.frac (104791131626363176349893203638486635074356377594326413948792580128110416080481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0ae943d4767def3d
  have hBridge2 : q11EdgeS005G006082F03AtanP3 = N3.frac (5824295454211693267070882721083219669652000836104019472489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0cb7b4bc3afeab3b
  have hBridge3 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge10 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5824295454211693267070882721083219669652000836104019472489 : Int) * (17992070019488124729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (104791131626363176349893203638486635074356377594326413948792580128110416080481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F03AtanP3 * (q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (104791131626363176349893203638486635074356377594326413948792580128110416080481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104791131626363176349893203638486635074356377594326413948792580128110416080481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (104791131626363176349893203638486635074356377594326413948792580128110416080481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F03AtanP3 * (q11EdgeS005G006082F03AtanDown ^ 2)) = q11EdgeS005G006082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03AtanDown ^ 2) 3 q11EdgeS005G006082F03AtanP3 q11EdgeS005G006082F03AtanP4 q11EdgeS005G006082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f69cce54a8943d6 : q11EdgeS005G006082F03AtanP5 = N3.frac (1885409377642922757937245217747247930658499319752115718570506634918926794335482373330501030314649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanP5_exact : (q11EdgeS005G006082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G006082F03AtanP5 = N3.frac (1885409377642922757937245217747247930658499319752115718570506634918926794335482373330501030314649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f69cce54a8943d6
  have hBridge2 : q11EdgeS005G006082F03AtanP4 = N3.frac (104791131626363176349893203638486635074356377594326413948792580128110416080481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0ae943d4767def3d
  have hBridge3 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge10 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104791131626363176349893203638486635074356377594326413948792580128110416080481 : Int) * (17992070019488124729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1885409377642922757937245217747247930658499319752115718570506634918926794335482373330501030314649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F03AtanP4 * (q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (1885409377642922757937245217747247930658499319752115718570506634918926794335482373330501030314649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1885409377642922757937245217747247930658499319752115718570506634918926794335482373330501030314649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1885409377642922757937245217747247930658499319752115718570506634918926794335482373330501030314649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F03AtanP4 * (q11EdgeS005G006082F03AtanDown ^ 2)) = q11EdgeS005G006082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03AtanDown ^ 2) 4 q11EdgeS005G006082F03AtanP4 q11EdgeS005G006082F03AtanP5 q11EdgeS005G006082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_661808c17a7d799a : q11EdgeS005G006082F03AtanP6 = N3.frac (33922417537950994382131514295667436633879997925092426503911739796069270090581714515558518834339034052264889827855121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanP6_exact : (q11EdgeS005G006082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G006082F03AtanP6 = N3.frac (33922417537950994382131514295667436633879997925092426503911739796069270090581714515558518834339034052264889827855121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_661808c17a7d799a
  have hBridge2 : q11EdgeS005G006082F03AtanP5 = N3.frac (1885409377642922757937245217747247930658499319752115718570506634918926794335482373330501030314649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f69cce54a8943d6
  have hBridge3 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4241706027 : Int) * (-4241706027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17992070019488124729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F03AtanDown ^ 2) = (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanDown) := pow_two q11EdgeS005G006082F03AtanDown
  have hBridge10 : (q11EdgeS005G006082F03AtanDown ^ 2) = N3.frac (17992070019488124729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1885409377642922757937245217747247930658499319752115718570506634918926794335482373330501030314649 : Int) * (17992070019488124729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (33922417537950994382131514295667436633879997925092426503911739796069270090581714515558518834339034052264889827855121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F03AtanP5 * (q11EdgeS005G006082F03AtanDown ^ 2)) = N3.frac (33922417537950994382131514295667436633879997925092426503911739796069270090581714515558518834339034052264889827855121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33922417537950994382131514295667436633879997925092426503911739796069270090581714515558518834339034052264889827855121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (33922417537950994382131514295667436633879997925092426503911739796069270090581714515558518834339034052264889827855121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F03AtanP5 * (q11EdgeS005G006082F03AtanDown ^ 2)) = q11EdgeS005G006082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F03AtanDown ^ 2) 5 q11EdgeS005G006082F03AtanP5 q11EdgeS005G006082F03AtanP6 q11EdgeS005G006082F03AtanP5_exact hBridge19
def q11EdgeS005G006082F03AtanSeries : QI := ⟨((-1244602442088272054323162627981026264218836171895116617667480417396101116488367318301441283588752005073951362135211353833180134207655118781730685937938439 : Rat) / (385 * 2 ^ 507)), ((-1244602441941559018206016988466929981785870726113044133437709093832356788450743781652665785116500440086353813283201049197255571011791003998381876292980729 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS005G006082F03AtanShifted : QI := ⟨((3650051545431407812617113178531255659616425068227746165825902927320586848506322370868941275566710351803790599876950638414386280339629922326045112108130931291273872848041 : Rat) / (36716461181640625 * 2 ^ 507)), ((3650051545445399458090571565699027955104922365734212140316282600670134119632983360047439586175182822003079220744837316954112151881938389750630193442256466716396711791447 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS005G006082F03AtanPositive : QI := ⟨((20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993 : Rat) / (36716461181640625 * 2 ^ 507)), ((20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS005G006082F03AtanValue : QI := ⟨((1466235181231 : Rat) / 1099511627776), ((1466235181233 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1f3493cda3e215a9 : q11EdgeS005G006082F03AtanSeries.lo = N3.frac (-1244602442088272054323162627981026264218836171895116617667480417396101116488367318301441283588752005073951362135211353833180134207655118781730685937938439) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65ccef3987db5504 : q11EdgeS005G006082F03AtanSeries.hi = N3.frac (-1244602441941559018206016988466929981785870726113044133437709093832356788450743781652665785116500440086353813283201049197255571011791003998381876292980729) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanSeries_exact : atser q11EdgeS005G006082F03AtanRatio = q11EdgeS005G006082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082F03AtanRatio q11EdgeS005G006082F03AtanDown q11EdgeS005G006082F03AtanUp q11EdgeS005G006082F03AtanH0 q11EdgeS005G006082F03AtanP6 q11EdgeS005G006082F03AtanSeries
    q11EdgeS005G006082F03AtanDown_exact q11EdgeS005G006082F03AtanUp_exact q11EdgeS005G006082F03AtanH0_exact q11EdgeS005G006082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F03AtanDown = N3.frac (-4241706027) (549755813888) := by simp only [q11EdgeS005G006082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F03AtanUp = N3.frac (-8483412053) (1099511627776) := by simp only [q11EdgeS005G006082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F03AtanH0 = N3.frac (970846167912966525442697859035529676668258487173220221125144634349315695426194525333809928731394335084958934157776823573) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_587a6ed3f768ead2
  have hBridge7 : q11EdgeS005G006082F03AtanP6 = N3.frac (33922417537950994382131514295667436633879997925092426503911739796069270090581714515558518834339034052264889827855121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_661808c17a7d799a
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-4241706027 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-4241706027 : Int) * (970846167912966525442697859035529676668258487173220221125144634349315695426194525333809928731394335084958934157776823573 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-4118044041726284122419540351811002636661113304636550404944798716766203608614985651782825761572395815243527868064538121470509774471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanH0) = N3.frac (-4118044041726284122419540351811002636661113304636550404944798716766203608614985651782825761572395815243527868064538121470509774471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G006082F03AtanDown) = N3.frac (4241706027) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4241706027) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4241706027 : Int) * (33922417537950994382131514295667436633879997925092426503911739796069270090581714515558518834339034052264889827855121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (143888922921137234101330385294569225957569379593612040033696965769042773852711294396637954610808895300850216183304059228514267 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G006082F03AtanDown) * q11EdgeS005G006082F03AtanP6) = N3.frac (143888922921137234101330385294569225957569379593612040033696965769042773852711294396637954610808895300850216183304059228514267) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (143888922921137234101330385294569225957569379593612040033696965769042773852711294396637954610808895300850216183304059228514267 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11068378686241325700102337330351478919813029199508618464130535828387905680977791876664458046985299638526939706408004556039559 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G006082F03AtanDown) * q11EdgeS005G006082F03AtanP6) / (13 : Rat)) = N3.frac (11068378686241325700102337330351478919813029199508618464130535828387905680977791876664458046985299638526939706408004556039559) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-4118044041726284122419540351811002636661113304636550404944798716766203608614985651782825761572395815243527868064538121470509774471 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (11068378686241325700102337330351478919813029199508618464130535828387905680977791876664458046985299638526939706408004556039559 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-1244602442088272054323162627981026264218836171895116617667480417396101116488367318301441283588752005073951362135211353833180134207655118781730685937938439 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanH0) - (((-q11EdgeS005G006082F03AtanDown) * q11EdgeS005G006082F03AtanP6) / (13 : Rat))) = N3.frac (-1244602442088272054323162627981026264218836171895116617667480417396101116488367318301441283588752005073951362135211353833180134207655118781730685937938439) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-4118044041726284122419540351811002636661113304636550404944798716766203608614985651782825761572395815243527868064538121470509774471 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (11068378686241325700102337330351478919813029199508618464130535828387905680977791876664458046985299638526939706408004556039559 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-1244602442088272054323162619458374675813015382816316873296841649140068632866731100920928695730064630721051617103578657654499412541911544847567177787478009 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanH0) + (((-q11EdgeS005G006082F03AtanDown) * q11EdgeS005G006082F03AtanP6) / (13 : Rat))) = N3.frac (-1244602442088272054323162619458374675813015382816316873296841649140068632866731100920928695730064630721051617103578657654499412541911544847567177787478009) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-8483412053 : Int) * 549755813888 - (-4241706027 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G006082F03AtanUp - q11EdgeS005G006082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-1244602442088272054323162619458374675813015382816316873296841649140068632866731100920928695730064630721051617103578657654499412541911544847567177787478009 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (-1244602441941559018206016988466929981785870726113044133437709093832356788450743781652665785116500440086353813283201049197255571011791003998381876292980729 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanH0) + (((-q11EdgeS005G006082F03AtanDown) * q11EdgeS005G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F03AtanUp - q11EdgeS005G006082F03AtanDown)) = N3.frac (-1244602441941559018206016988466929981785870726113044133437709093832356788450743781652665785116500440086353813283201049197255571011791003998381876292980729) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G006082F03AtanSeries.lo = N3.frac (-1244602442088272054323162627981026264218836171895116617667480417396101116488367318301441283588752005073951362135211353833180134207655118781730685937938439) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f3493cda3e215a9
  have hBridge53 : q11EdgeS005G006082F03AtanSeries.hi = N3.frac (-1244602441941559018206016988466929981785870726113044133437709093832356788450743781652665785116500440086353813283201049197255571011791003998381876292980729) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65ccef3987db5504
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-1244602442088272054323162627981026264218836171895116617667480417396101116488367318301441283588752005073951362135211353833180134207655118781730685937938439 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-1244602442088272054323162627981026264218836171895116617667480417396101116488367318301441283588752005073951362135211353833180134207655118781730685937938439 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanH0) - (((-q11EdgeS005G006082F03AtanDown) * q11EdgeS005G006082F03AtanP6) / (13 : Rat))) = q11EdgeS005G006082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-1244602441941559018206016988466929981785870726113044133437709093832356788450743781652665785116500440086353813283201049197255571011791003998381876292980729 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (-1244602441941559018206016988466929981785870726113044133437709093832356788450743781652665785116500440086353813283201049197255571011791003998381876292980729 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G006082F03AtanDown * q11EdgeS005G006082F03AtanH0) + (((-q11EdgeS005G006082F03AtanDown) * q11EdgeS005G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F03AtanUp - q11EdgeS005G006082F03AtanDown)) = q11EdgeS005G006082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4fffeded02de45ff : q11EdgeS005G006082F03AtanShifted.lo = N3.frac (3650051545431407812617113178531255659616425068227746165825902927320586848506322370868941275566710351803790599876950638414386280339629922326045112108130931291273872848041) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c1f4761c64c1d6b : q11EdgeS005G006082F03AtanShifted.hi = N3.frac (3650051545445399458090571565699027955104922365734212140316282600670134119632983360047439586175182822003079220744837316954112151881938389750630193442256466716396711791447) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanShifted_exact : atanS q11EdgeS005G006082F03AtanReduced = q11EdgeS005G006082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082F03AtanReduced q11EdgeS005G006082F03AtanRatio q11EdgeS005G006082F03AtanIndex q11EdgeS005G006082F03AtanSeries q11EdgeS005G006082F03AtanShifted
    q11EdgeS005G006082F03AtanIndex_exact q11EdgeS005G006082F03AtanRatio_exact q11EdgeS005G006082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F03AtanSeries.lo = N3.frac (-1244602442088272054323162627981026264218836171895116617667480417396101116488367318301441283588752005073951362135211353833180134207655118781730685937938439) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f3493cda3e215a9
  have hBridge9 : q11EdgeS005G006082F03AtanSeries.hi = N3.frac (-1244602441941559018206016988466929981785870726113044133437709093832356788450743781652665785116500440086353813283201049197255571011791003998381876292980729) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65ccef3987db5504
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-1244602442088272054323162627981026264218836171895116617667480417396101116488367318301441283588752005073951362135211353833180134207655118781730685937938439 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (3650051545431407812617113178531255659616425068227746165825902927320586848506322370868941275566710351803790599876950638414386280339629922326045112108130931291273872848041 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G006082F03AtanSeries.lo) = N3.frac (3650051545431407812617113178531255659616425068227746165825902927320586848506322370868941275566710351803790599876950638414386280339629922326045112108130931291273872848041) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (-1244602441941559018206016988466929981785870726113044133437709093832356788450743781652665785116500440086353813283201049197255571011791003998381876292980729 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (3650051545445399458090571565699027955104922365734212140316282600670134119632983360047439586175182822003079220744837316954112151881938389750630193442256466716396711791447 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G006082F03AtanSeries.hi) = N3.frac (3650051545445399458090571565699027955104922365734212140316282600670134119632983360047439586175182822003079220744837316954112151881938389750630193442256466716396711791447) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082F03AtanShifted.lo = N3.frac (3650051545431407812617113178531255659616425068227746165825902927320586848506322370868941275566710351803790599876950638414386280339629922326045112108130931291273872848041) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fffeded02de45ff
  have hBridge21 : q11EdgeS005G006082F03AtanShifted.hi = N3.frac (3650051545445399458090571565699027955104922365734212140316282600670134119632983360047439586175182822003079220744837316954112151881938389750630193442256466716396711791447) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c1f4761c64c1d6b
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (3650051545431407812617113178531255659616425068227746165825902927320586848506322370868941275566710351803790599876950638414386280339629922326045112108130931291273872848041 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (3650051545431407812617113178531255659616425068227746165825902927320586848506322370868941275566710351803790599876950638414386280339629922326045112108130931291273872848041 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G006082F03AtanSeries.lo) = q11EdgeS005G006082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (3650051545445399458090571565699027955104922365734212140316282600670134119632983360047439586175182822003079220744837316954112151881938389750630193442256466716396711791447 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (3650051545445399458090571565699027955104922365734212140316282600670134119632983360047439586175182822003079220744837316954112151881938389750630193442256466716396711791447 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G006082F03AtanSeries.hi) = q11EdgeS005G006082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f0b670cc29b5fbc6 : q11EdgeS005G006082F03AtanPositive.lo = N3.frac (20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51a5ed3112c31c7f : q11EdgeS005G006082F03AtanPositive.hi = N3.frac (20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F03AtanPositive_exact : atanP q11EdgeS005G006082F03AtanMagnitude = q11EdgeS005G006082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082F03AtanMagnitude q11EdgeS005G006082F03AtanReduced q11EdgeS005G006082F03AtanShifted q11EdgeS005G006082F03AtanPositive
    q11EdgeS005G006082F03AtanReduced_exact q11EdgeS005G006082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F03AtanMagnitude = N3.frac (43985594723607570645021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 10636505815850000000000 < (43985594723607570645021 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G006082F03AtanShifted.lo = N3.frac (3650051545431407812617113178531255659616425068227746165825902927320586848506322370868941275566710351803790599876950638414386280339629922326045112108130931291273872848041) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fffeded02de45ff
  have hBridge24 : q11EdgeS005G006082F03AtanShifted.hi = N3.frac (3650051545445399458090571565699027955104922365734212140316282600670134119632983360047439586175182822003079220744837316954112151881938389750630193442256466716396711791447) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c1f4761c64c1d6b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (3650051545445399458090571565699027955104922365734212140316282600670134119632983360047439586175182822003079220744837316954112151881938389750630193442256466716396711791447 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F03AtanShifted.hi) = N3.frac (20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (3650051545431407812617113178531255659616425068227746165825902927320586848506322370868941275566710351803790599876950638414386280339629922326045112108130931291273872848041 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F03AtanShifted.lo) = N3.frac (20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G006082F03AtanPositive.lo = N3.frac (20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0b670cc29b5fbc6
  have hBridge46 : q11EdgeS005G006082F03AtanPositive.hi = N3.frac (20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51a5ed3112c31c7f
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F03AtanShifted.hi) = q11EdgeS005G006082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F03AtanShifted.lo) = q11EdgeS005G006082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G006082F03AtanValue_exact : atanI q11EdgeS005G006082F03AtanArgument = q11EdgeS005G006082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082F03AtanArgument q11EdgeS005G006082F03AtanMagnitude q11EdgeS005G006082F03AtanPositive q11EdgeS005G006082F03AtanValue
    q11EdgeS005G006082F03AtanMagnitude_exact q11EdgeS005G006082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F03AtanArgument = N3.frac (43985594723607570645021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (43985594723607570645021 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F03AtanPositive.lo = N3.frac (20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0b670cc29b5fbc6
  have hBridge10 : q11EdgeS005G006082F03AtanPositive.hi = N3.frac (20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51a5ed3112c31c7f
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1466235181231 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7461549644765148192151926477078509006222941390859525630635047714448472842207729417188096692718133985653361477851491086265413083816395968373959662770028649248127417581568 rfl
  have hInt13 : (20515042791389887970517042938200334417325792626098476993430819352739297172710497096817508860193055684071929153067693038291603091945406294459839654124908230281596869325993 : Int) * 1099511627776 < ((1466235181231 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7922427211192061524096584671342214548506150256193452200798877782585359086696075558764771783178754448222265638714800751363354540331136701615438324557971350751872582418431 rfl
  have hBridge14 : (rdn q11EdgeS005G006082F03AtanPositive.lo) = N3.frac (1466235181231) 1099511627776 := root129_rdn_cert (1466235181231 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1466235181233 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7461549763169179127749474037508527961687963677641437393790531170288260413838814977081965504674662972411058244925529505283548301399619489630791920017305489213279923339263 rfl
  have hInt17 : (20515042791403879616067421209647892761395532479347046585694844484324109332994327713481176330446047179150982116315064159000707099070546221072568573579771429056666698206039 : Int) * 1099511627776 ≤ (1466235181233 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7922427092788030588499037110912195593041127969411540437643394326745571515064989998870902971222225461464568871640762332345219322747913180358606067310694510786720076660736 rfl
  have hBridge18 : (rup q11EdgeS005G006082F03AtanPositive.hi) = N3.frac (1466235181233) 1099511627776 := root129_rup_cert (1466235181233 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082F03AtanValue.lo = N3.frac (1466235181231) (1099511627776) := by simp only [q11EdgeS005G006082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082F03AtanValue.hi = N3.frac (1466235181233) (1099511627776) := by simp only [q11EdgeS005G006082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1466235181231 : Int) * 1099511627776 = (1466235181231 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082F03AtanPositive.lo) = q11EdgeS005G006082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1466235181233 : Int) * 1099511627776 = (1466235181233 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082F03AtanPositive.hi) = q11EdgeS005G006082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082F03 : EV := ⟨⟨((1172297388573 : Rat) / 274877906944), ((4689189554527 : Rat) / 1099511627776)⟩, ⟨((1737972305201 : Rat) / 1099511627776), ((868986152625 : Rat) / 549755813888)⟩, ⟨((1466235181231 : Rat) / 1099511627776), ((1466235181233 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G006082F03AtU_exact : edge q11EdgeS005G006082F03U q11EdgeS005G006082Y = q11EdgeS005G006082F03 := by
  refine q11Edge082_exact q11EdgeS005G006082F03U q11EdgeS005G006082Y q11EdgeS005G006082F03LogArgument q11EdgeS005G006082F03AtanArgument q11EdgeS005G006082F03LogValue q11EdgeS005G006082F03AtanValue q11EdgeS005G006082F03
    q11EdgeS005G006082F03LogArgument_exact q11EdgeS005G006082F03AtanArgument_exact q11EdgeS005G006082F03LogValue_exact q11EdgeS005G006082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F03U = N3.frac (43985594723607570645021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (43985594723607570645021 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082F03LogValue.lo = N3.frac (1737972305201) (549755813888) := by simp only [q11EdgeS005G006082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082F03LogValue.hi = N3.frac (868986152625) (274877906944) := by simp only [q11EdgeS005G006082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1737972305201 : Int) * (1099511627776 : Int) = (1737972305201 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.lo) = N3.frac (1737972305201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (868986152625 : Int) * (549755813888 : Int) = (868986152625 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.hi) = N3.frac (868986152625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082F03AtanValue.lo = N3.frac (1466235181231) (1099511627776) := by simp only [q11EdgeS005G006082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082F03AtanValue.hi = N3.frac (1466235181233) (1099511627776) := by simp only [q11EdgeS005G006082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1737972305201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (638460677425 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.lo) - (1 : Rat)) = N3.frac (638460677425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (43985594723607570645021 : Int) * (638460677425 : Int) * (409667630490042257029601217740800 : Int) = (1123322904167039807755146074534037 : Int) * 9314763485464078645000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.lo) - (1 : Rat))) = N3.frac (1123322904167039807755146074534037) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (1466235181231 : Int) * (16002641816017275665218797568 : Int) = (24368154738386578534861484375 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082F03AtanValue.lo) = N3.frac (24368154738386578534861484375) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1123322904167039807755146074534037 : Int) * 16002641816017275665218797568 + (24368154738386578534861484375 : Int) * 409667630490042257029601217740800) * (409667630490042257029601217740800 : Int) = (1747147665469736218247600074534037 : Int) * 409667630490042257029601217740800 * 16002641816017275665218797568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F03AtanValue.lo)) = N3.frac (1747147665469736218247600074534037) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((868986152625 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (319230338737 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.hi) - (1 : Rat)) = N3.frac (319230338737) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (43985594723607570645021 : Int) * (319230338737 : Int) * (5120845381125528212870015221760000 : Int) = (14041536303165644667667711412478477 : Int) * 9314763485464078645000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.hi) - (1 : Rat))) = N3.frac (14041536303165644667667711412478477) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (1466235181233 : Int) * (16002641816017275665218797568 : Int) = (24368154738419817615536015625 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082F03AtanValue.hi) = N3.frac (24368154738419817615536015625) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((14041536303165644667667711412478477 : Int) * 16002641816017275665218797568 + (24368154738419817615536015625 : Int) * 5120845381125528212870015221760000) * (5120845381125528212870015221760000 : Int) = (21839345819459986304639236412478477 : Int) * 5120845381125528212870015221760000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F03AtanValue.hi)) = N3.frac (21839345819459986304639236412478477) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (409667630490042257029601217740800 : Nat) := by decide +kernel
  have hInt79 : (4689189554292 : Int) * 409667630490042257029601217740800 ≤ (1747147665469736218247600074534037 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1747147665469736218247600074534037 : Int) * 1099511627776 < ((4689189554292 : Int)+1) * 409667630490042257029601217740800 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F03AtanValue.lo))) = N3.frac (4689189554292) 1099511627776 := root129_rdn_cert (4689189554292 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5120845381125528212870015221760000 : Nat) := by decide +kernel
  have hInt83 : ((4689189554527 : Int)-1) * 5120845381125528212870015221760000 < (21839345819459986304639236412478477 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (21839345819459986304639236412478477 : Int) * 1099511627776 ≤ (4689189554527 : Int) * 5120845381125528212870015221760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F03AtanValue.hi))) = N3.frac (4689189554527) 1099511627776 := root129_rup_cert (4689189554527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082F03.g.lo = N3.frac (1172297388573) (274877906944) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4689189554292 : Int) * 274877906944 = (1172297388573 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F03AtanValue.lo))) = q11EdgeS005G006082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082F03.g.hi = N3.frac (4689189554527) (1099511627776) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4689189554527 : Int) * 1099511627776 = (4689189554527 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F03AtanValue.hi))) = q11EdgeS005G006082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082F03.l.lo = N3.frac (1737972305201) (1099511627776) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1737972305201 : Int) * 1099511627776 = (1737972305201 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.lo) = q11EdgeS005G006082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082F03.l.hi = N3.frac (868986152625) (549755813888) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (868986152625 : Int) * 549755813888 = (868986152625 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F03LogValue.hi) = q11EdgeS005G006082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082F03.a.lo = N3.frac (1466235181231) (1099511627776) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1466235181231 : Int) * 1099511627776 = (1466235181231 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082F03AtanValue.lo = q11EdgeS005G006082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082F03.a.hi = N3.frac (1466235181233) (1099511627776) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1466235181233 : Int) * 1099511627776 = (1466235181233 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082F03AtanValue.hi = q11EdgeS005G006082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082F03_exact : edge (q11EdgeS005G006082X + frequencyEdge 3) q11EdgeS005G006082Y = q11EdgeS005G006082F03 := by
  rw [q11EdgeS005G006082F03U_exact]
  exact q11EdgeS005G006082F03AtU_exact

end Li2Lean.P0.Q11Data
end
