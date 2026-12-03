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

def q11EdgeS005G006082F01U : Rat := ((25356067752679413355021 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082F01LogArgument : Rat := ((756065427849079709738736313272564891385910441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082F01AtanArgument : Rat := ((25356067752679413355021 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082F01U_exact : q11EdgeS005G006082X + frequencyEdge 1 = q11EdgeS005G006082F01U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 2 + (3 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (25356067752679413355021 : Int) * 9314763485464078645000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X + frequencyEdge 1) = N3.frac (25356067752679413355021) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082F01U = N3.frac (25356067752679413355021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (25356067752679413355021 : Int) * 9314763485464078645000 = (25356067752679413355021 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X + frequencyEdge 1) = q11EdgeS005G006082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082F01LogArgument_exact : q11EdgeS005G006082F01U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082F01LogArgument := by
  have hBridge1 : q11EdgeS005G006082F01U = N3.frac (25356067752679413355021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25356067752679413355021 : Int) * (25356067752679413355021 : Int) * (86764818790134910858443924638745036025000000 : Int) = (642930171878468835627513813272564891385910441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F01U * q11EdgeS005G006082F01U) = N3.frac (642930171878468835627513813272564891385910441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01U ^ 2) = (q11EdgeS005G006082F01U * q11EdgeS005G006082F01U) := pow_two q11EdgeS005G006082F01U
  have hBridge8 : (q11EdgeS005G006082F01U ^ 2) = N3.frac (642930171878468835627513813272564891385910441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((642930171878468835627513813272564891385910441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (756065427849079709738736313272564891385910441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082F01U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (756065427849079709738736313272564891385910441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082F01LogArgument = N3.frac (756065427849079709738736313272564891385910441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (756065427849079709738736313272564891385910441 : Int) * 86764818790134910858443924638745036025000000 = (756065427849079709738736313272564891385910441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082F01U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082F01AtanArgument_exact : q11EdgeS005G006082F01U / q11EdgeS005G006082Y = q11EdgeS005G006082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G006082F01U = N3.frac (25356067752679413355021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (25356067752679413355021 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (25356067752679413355021 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F01U / q11EdgeS005G006082Y) = N3.frac (25356067752679413355021) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082F01AtanArgument = N3.frac (25356067752679413355021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25356067752679413355021 : Int) * 10636505815850000000000 = (25356067752679413355021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F01U / q11EdgeS005G006082Y) = q11EdgeS005G006082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082F01LogK : Int := 3
def q11EdgeS005G006082F01LogDown : Rat := ((598818983367 : Rat) / 549755813888)
def q11EdgeS005G006082F01LogUp : Rat := ((1197637966735 : Rat) / 1099511627776)
def q11EdgeS005G006082F01LogY : Rat := ((49063169479 : Rat) / 1148574797255)
theorem q11EdgeS005G006082F01LogK_exact : logRed q11EdgeS005G006082F01LogArgument = q11EdgeS005G006082F01LogK := by
  have hBridge1 : q11EdgeS005G006082F01LogArgument = N3.frac (756065427849079709738736313272564891385910441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (5769797187326627054904204597394280536459161 : Int) * 756065427849079709738736313272564891385910441 + (-50277799687337305538860322923302143018956256 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082F01LogArgument.num = (756065427849079709738736313272564891385910441 : Int) ∧ q11EdgeS005G006082F01LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (5769797187326627054904204597394280536459161) (-50277799687337305538860322923302143018956256) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 756065427849079709738736313272564891385910441 := by decide +kernel
  have hInt6 : (756065427849079709738736313272564891385910441 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 756065427849079709738736313272564891385910441 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 86764818790134910858443924638745036025000000 := by decide +kernel
  have hInt9 : (86764818790134910858443924638745036025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 86764818790134910858443924638745036025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1388237100642158573735102794219920576400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (756065427849079709738736313272564891385910441 : Int) * 1 * (1388237100642158573735102794219920576400000000 : Int) = (756065427849079709738736313272564891385910441 : Int) * 86764818790134910858443924638745036025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F01LogArgument / pow2z (4 : Int)) = N3.frac (756065427849079709738736313272564891385910441) (1388237100642158573735102794219920576400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1388237100642158573735102794219920576400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (756065427849079709738736313272564891385910441 : Int) * 3 ≤ (4 : Int) * 1388237100642158573735102794219920576400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1388237100642158573735102794219920576400000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (756065427849079709738736313272564891385910441 : Int) * 3 < (2 : Int) * 1388237100642158573735102794219920576400000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G006082F01LogArgument / pow2z (4 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 145 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 756065427849079709738736313272564891385910441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G006082F01LogArgument 4 he hBridge42 hBridge46
theorem q11EdgeS005G006082F01LogDown_exact : rdn (q11EdgeS005G006082F01LogArgument / pow2z q11EdgeS005G006082F01LogK) = q11EdgeS005G006082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F01LogArgument = N3.frac (756065427849079709738736313272564891385910441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (694118550321079286867551397109960288200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (756065427849079709738736313272564891385910441 : Int) * 1 * (694118550321079286867551397109960288200000000 : Int) = (756065427849079709738736313272564891385910441 : Int) * 86764818790134910858443924638745036025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F01LogArgument / pow2z q11EdgeS005G006082F01LogK) = N3.frac (756065427849079709738736313272564891385910441) (694118550321079286867551397109960288200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (694118550321079286867551397109960288200000000 : Nat) := by decide +kernel
  have hInt17 : (1197637966734 : Int) * 694118550321079286867551397109960288200000000 ≤ (756065427849079709738736313272564891385910441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (756065427849079709738736313272564891385910441 : Int) * 1099511627776 < ((1197637966734 : Int)+1) * 694118550321079286867551397109960288200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082F01LogArgument / pow2z q11EdgeS005G006082F01LogK)) = N3.frac (1197637966734) 1099511627776 := root129_rdn_cert (1197637966734 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F01LogDown = N3.frac (598818983367) (549755813888) := by simp only [q11EdgeS005G006082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1197637966734 : Int) * 549755813888 = (598818983367 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082F01LogArgument / pow2z q11EdgeS005G006082F01LogK)) = q11EdgeS005G006082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F01LogUp_exact : rup (q11EdgeS005G006082F01LogArgument / pow2z q11EdgeS005G006082F01LogK) = q11EdgeS005G006082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G006082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F01LogArgument = N3.frac (756065427849079709738736313272564891385910441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (694118550321079286867551397109960288200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (756065427849079709738736313272564891385910441 : Int) * 1 * (694118550321079286867551397109960288200000000 : Int) = (756065427849079709738736313272564891385910441 : Int) * 86764818790134910858443924638745036025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F01LogArgument / pow2z q11EdgeS005G006082F01LogK) = N3.frac (756065427849079709738736313272564891385910441) (694118550321079286867551397109960288200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (694118550321079286867551397109960288200000000 : Nat) := by decide +kernel
  have hInt17 : ((1197637966735 : Int)-1) * 694118550321079286867551397109960288200000000 < (756065427849079709738736313272564891385910441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (756065427849079709738736313272564891385910441 : Int) * 1099511627776 ≤ (1197637966735 : Int) * 694118550321079286867551397109960288200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082F01LogArgument / pow2z q11EdgeS005G006082F01LogK)) = N3.frac (1197637966735) 1099511627776 := root129_rup_cert (1197637966735 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F01LogUp = N3.frac (1197637966735) (1099511627776) := by simp only [q11EdgeS005G006082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1197637966735 : Int) * 1099511627776 = (1197637966735 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082F01LogArgument / pow2z q11EdgeS005G006082F01LogK)) = q11EdgeS005G006082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F01LogY_exact : logCoordinate q11EdgeS005G006082F01LogDown = q11EdgeS005G006082F01LogY := by
  have hBridge1 : q11EdgeS005G006082F01LogDown = N3.frac (598818983367) (549755813888) := by simp only [q11EdgeS005G006082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((598818983367 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49063169479 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082F01LogDown - (1 : Rat)) = N3.frac (49063169479) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((598818983367 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148574797255 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F01LogDown + (1 : Rat)) = N3.frac (1148574797255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49063169479 : Int) * 549755813888 * (1148574797255 : Int) = (49063169479 : Int) * 549755813888 * (1148574797255 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082F01LogDown - (1 : Rat)) / (q11EdgeS005G006082F01LogDown + (1 : Rat))) = N3.frac (49063169479) (1148574797255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082F01LogDown = ((q11EdgeS005G006082F01LogDown - (1 : Rat)) / (q11EdgeS005G006082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082F01LogDown = N3.frac (49063169479) (1148574797255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49063169479 : Int) * 1148574797255 = (49063169479 : Int) * 1148574797255 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082F01LogDown = q11EdgeS005G006082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082F01LogH0 : Rat := ((2770705850160666956545600607526607597482279393036899613746122488719636510165854465022172290501112467853557122811631386246588 : Rat) / 2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125)
def q11EdgeS005G006082F01LogH1 : Rat := ((700425703815607623659810941120555312213371409750964167321760025224415145963156986654280701537281543 : Rat) / 2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125)
def q11EdgeS005G006082F01LogH2 : Rat := ((318629074775306416766266805687130309443393047931328256943049778480574318048 : Rat) / 1591068690108295280063522260406822564793259220914659698562772239642676453125)
def q11EdgeS005G006082F01LogH3 : Rat := ((172539749700257626188802244427791096770816114729103 : Rat) / 1206064028434569946323261499859545234874323213183125)
def q11EdgeS005G006082F01LogH4 : Rat := ((14533129465176933605068244 : Rat) / 130603182424047071197967475)
def q11EdgeS005G006082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F01LogP1 : Rat := ((2407194599325077131441 : Rat) / 1319224064889364355535025)
def q11EdgeS005G006082F01LogP2 : Rat := ((5794585839019818631232051715703909190736481 : Rat) / 1740352133383217815762282106579430353354001750625)
def q11EdgeS005G006082F01LogP3 : Rat := ((13948695737014078205498570453520136070485307147300689973630799121 : Rat) / 2295914415740685829817492439259484220480893536673390618416698758503140625)
def q11EdgeS005G006082F01LogP4 : Rat := ((33577225045769015440771612767610964282873878928363675765679835207033117588863184263361 : Rat) / 3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625)
def q11EdgeS005G006082F01LogP5 : Rat := ((80826914790497889770200522120077427469034132778273496456552887723509977580363283922779279135785406557433201 : Rat) / 3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625)
def q11EdgeS005G006082F01LogP6 : Rat := ((194566112763794718379045237485091017279428442044957177953538009402540114182325153764584532193071740105727326244721734997054372641 : Rat) / 5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625)
theorem q11EdgeS005G006082F01LogH6_exact : hsum (q11EdgeS005G006082F01LogY ^ 2) 6 0 = q11EdgeS005G006082F01LogH6 := by
  have hBridge1 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge8 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082F01LogH5_exact : hsum (q11EdgeS005G006082F01LogY ^ 2) 5 1 = q11EdgeS005G006082F01LogH5 := by
  have hBridge1 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge8 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2407194599325077131441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1319224064889364355535025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH6)) = q11EdgeS005G006082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 5 0 q11EdgeS005G006082F01LogH6 q11EdgeS005G006082F01LogH5 q11EdgeS005G006082F01LogH6_exact hBridge32
theorem q11EdgeS005G006082F01LogH4_exact : hsum (q11EdgeS005G006082F01LogY ^ 2) 4 2 = q11EdgeS005G006082F01LogH4 := by
  have hBridge1 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge8 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F01LogH4 = N3.frac (14533129465176933605068244) (130603182424047071197967475) := by simp only [q11EdgeS005G006082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14511464713783007910885275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2407194599325077131441 : Int) * (1 : Int) * (14511464713783007910885275 : Int) = (2407194599325077131441 : Int) * 1319224064889364355535025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH5) = N3.frac (2407194599325077131441) (14511464713783007910885275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14511464713783007910885275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (130603182424047071197967475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14511464713783007910885275 + (2407194599325077131441 : Int) * 9) * (130603182424047071197967475 : Int) = (14533129465176933605068244 : Int) * 9 * 14511464713783007910885275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH5)) = N3.frac (14533129465176933605068244) (130603182424047071197967475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130603182424047071197967475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130603182424047071197967475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14533129465176933605068244 : Int) * 130603182424047071197967475 = (14533129465176933605068244 : Int) * 130603182424047071197967475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH5)) = q11EdgeS005G006082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 4 1 q11EdgeS005G006082F01LogH5 q11EdgeS005G006082F01LogH4 q11EdgeS005G006082F01LogH5_exact hBridge32
theorem q11EdgeS005G006082F01LogH3_exact : hsum (q11EdgeS005G006082F01LogY ^ 2) 3 3 = q11EdgeS005G006082F01LogH3 := by
  have hBridge1 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge8 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F01LogH3 = N3.frac (172539749700257626188802244427791096770816114729103) (1206064028434569946323261499859545234874323213183125) := by simp only [q11EdgeS005G006082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F01LogH4 = N3.frac (14533129465176933605068244) (130603182424047071197967475) := by simp only [q11EdgeS005G006082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (130603182424047071197967475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (172294861204938563760465928551363604982046173311875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2407194599325077131441 : Int) * (14533129465176933605068244 : Int) * (172294861204938563760465928551363604982046173311875 : Int) = (34984070759866061190902268061070255538563059604 : Int) * 1319224064889364355535025 * 130603182424047071197967475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH4) = N3.frac (34984070759866061190902268061070255538563059604) (172294861204938563760465928551363604982046173311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (172294861204938563760465928551363604982046173311875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1206064028434569946323261499859545234874323213183125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 172294861204938563760465928551363604982046173311875 + (34984070759866061190902268061070255538563059604 : Int) * 7) * (1206064028434569946323261499859545234874323213183125 : Int) = (172539749700257626188802244427791096770816114729103 : Int) * 7 * 172294861204938563760465928551363604982046173311875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH4)) = N3.frac (172539749700257626188802244427791096770816114729103) (1206064028434569946323261499859545234874323213183125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1206064028434569946323261499859545234874323213183125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1206064028434569946323261499859545234874323213183125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (172539749700257626188802244427791096770816114729103 : Int) * 1206064028434569946323261499859545234874323213183125 = (172539749700257626188802244427791096770816114729103 : Int) * 1206064028434569946323261499859545234874323213183125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH4)) = q11EdgeS005G006082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 3 2 q11EdgeS005G006082F01LogH4 q11EdgeS005G006082F01LogH3 q11EdgeS005G006082F01LogH4_exact hBridge32
theorem q11EdgeS005G006082F01LogH2_exact : hsum (q11EdgeS005G006082F01LogY ^ 2) 2 4 = q11EdgeS005G006082F01LogH2 := by
  have hBridge1 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge8 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F01LogH2 = N3.frac (318629074775306416766266805687130309443393047931328256943049778480574318048) (1591068690108295280063522260406822564793259220914659698562772239642676453125) := by simp only [q11EdgeS005G006082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F01LogH3 = N3.frac (172539749700257626188802244427791096770816114729103) (1206064028434569946323261499859545234874323213183125) := by simp only [q11EdgeS005G006082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1206064028434569946323261499859545234874323213183125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1591068690108295280063522260406822564793259220914659698562772239642676453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2407194599325077131441 : Int) * (172539749700257626188802244427791096770816114729103 : Int) * (1591068690108295280063522260406822564793259220914659698562772239642676453125 : Int) = (415336753647360753562353605765796484741203748396317230495330552039027423 : Int) * 1319224064889364355535025 * 1206064028434569946323261499859545234874323213183125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH3) = N3.frac (415336753647360753562353605765796484741203748396317230495330552039027423) (1591068690108295280063522260406822564793259220914659698562772239642676453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1591068690108295280063522260406822564793259220914659698562772239642676453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1591068690108295280063522260406822564793259220914659698562772239642676453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1591068690108295280063522260406822564793259220914659698562772239642676453125 + (415336753647360753562353605765796484741203748396317230495330552039027423 : Int) * 5) * (1591068690108295280063522260406822564793259220914659698562772239642676453125 : Int) = (318629074775306416766266805687130309443393047931328256943049778480574318048 : Int) * 5 * 1591068690108295280063522260406822564793259220914659698562772239642676453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH3)) = N3.frac (318629074775306416766266805687130309443393047931328256943049778480574318048) (1591068690108295280063522260406822564793259220914659698562772239642676453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1591068690108295280063522260406822564793259220914659698562772239642676453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1591068690108295280063522260406822564793259220914659698562772239642676453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (318629074775306416766266805687130309443393047931328256943049778480574318048 : Int) * 1591068690108295280063522260406822564793259220914659698562772239642676453125 = (318629074775306416766266805687130309443393047931328256943049778480574318048 : Int) * 1591068690108295280063522260406822564793259220914659698562772239642676453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH3)) = q11EdgeS005G006082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 2 3 q11EdgeS005G006082F01LogH3 q11EdgeS005G006082F01LogH2 q11EdgeS005G006082F01LogH3_exact hBridge32
theorem q11EdgeS005G006082F01LogH1_exact : hsum (q11EdgeS005G006082F01LogY ^ 2) 1 5 = q11EdgeS005G006082F01LogH1 := by
  have hBridge1 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge8 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F01LogH1 = N3.frac (700425703815607623659810941120555312213371409750964167321760025224415145963156986654280701537281543) (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125) := by simp only [q11EdgeS005G006082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F01LogH2 = N3.frac (318629074775306416766266805687130309443393047931328256943049778480574318048) (1591068690108295280063522260406822564793259220914659698562772239642676453125) := by simp only [q11EdgeS005G006082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1591068690108295280063522260406822564793259220914659698562772239642676453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2407194599325077131441 : Int) * (318629074775306416766266805687130309443393047931328256943049778480574318048 : Int) * (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 : Int) = (767002187987063770631457001627221005268564907139466388400791686270578138513789413605258634547168 : Int) * 1319224064889364355535025 * 1591068690108295280063522260406822564793259220914659698562772239642676453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH2) = N3.frac (767002187987063770631457001627221005268564907139466388400791686270578138513789413605258634547168) (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 + (767002187987063770631457001627221005268564907139466388400791686270578138513789413605258634547168 : Int) * 3) * (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 : Int) = (700425703815607623659810941120555312213371409750964167321760025224415145963156986654280701537281543 : Int) * 3 * 2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH2)) = N3.frac (700425703815607623659810941120555312213371409750964167321760025224415145963156986654280701537281543) (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (700425703815607623659810941120555312213371409750964167321760025224415145963156986654280701537281543 : Int) * 2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 = (700425703815607623659810941120555312213371409750964167321760025224415145963156986654280701537281543 : Int) * 2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH2)) = q11EdgeS005G006082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 1 4 q11EdgeS005G006082F01LogH2 q11EdgeS005G006082F01LogH1 q11EdgeS005G006082F01LogH2_exact hBridge32
theorem q11EdgeS005G006082F01LogH0_exact : hsum (q11EdgeS005G006082F01LogY ^ 2) 0 6 = q11EdgeS005G006082F01LogH0 := by
  have hBridge1 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge8 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F01LogH0 = N3.frac (2770705850160666956545600607526607597482279393036899613746122488719636510165854465022172290501112467853557122811631386246588) (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125) := by simp only [q11EdgeS005G006082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F01LogH1 = N3.frac (700425703815607623659810941120555312213371409750964167321760025224415145963156986654280701537281543) (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125) := by simp only [q11EdgeS005G006082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2407194599325077131441 : Int) * (700425703815607623659810941120555312213371409750964167321760025224415145963156986654280701537281543 : Int) * (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 : Int) = (1686060971453396742161042725530249778216643064188833809024838675591252802955644829189915969264406217890930819915634293463 : Int) * 1319224064889364355535025 * 2098976104882861679667538452356784273624308534531474102800077700614433703473929591722026328708203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH1) = N3.frac (1686060971453396742161042725530249778216643064188833809024838675591252802955644829189915969264406217890930819915634293463) (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 + (1686060971453396742161042725530249778216643064188833809024838675591252802955644829189915969264406217890930819915634293463 : Int) * 1) * (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 : Int) = (2770705850160666956545600607526607597482279393036899613746122488719636510165854465022172290501112467853557122811631386246588 : Int) * 1 * 2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH1)) = N3.frac (2770705850160666956545600607526607597482279393036899613746122488719636510165854465022172290501112467853557122811631386246588) (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2770705850160666956545600607526607597482279393036899613746122488719636510165854465022172290501112467853557122811631386246588 : Int) * 2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 = (2770705850160666956545600607526607597482279393036899613746122488719636510165854465022172290501112467853557122811631386246588 : Int) * 2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F01LogY ^ 2) * q11EdgeS005G006082F01LogH1)) = q11EdgeS005G006082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 0 5 q11EdgeS005G006082F01LogH1 q11EdgeS005G006082F01LogH0 q11EdgeS005G006082F01LogH1_exact hBridge32
theorem q11EdgeS005G006082F01LogP0_exact : (q11EdgeS005G006082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F01LogP0 := by
  have hBridge1 : q11EdgeS005G006082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082F01LogP1_exact : (q11EdgeS005G006082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F01LogP1 := by
  have hBridge1 : q11EdgeS005G006082F01LogP1 = N3.frac (2407194599325077131441) (1319224064889364355535025) := by simp only [q11EdgeS005G006082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge10 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2407194599325077131441 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1 * 1319224064889364355535025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F01LogP0 * (q11EdgeS005G006082F01LogY ^ 2)) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2407194599325077131441 : Int) * 1319224064889364355535025 = (2407194599325077131441 : Int) * 1319224064889364355535025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F01LogP0 * (q11EdgeS005G006082F01LogY ^ 2)) = q11EdgeS005G006082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 0 q11EdgeS005G006082F01LogP0 q11EdgeS005G006082F01LogP1 q11EdgeS005G006082F01LogP0_exact hBridge19
theorem q11EdgeS005G006082F01LogP2_exact : (q11EdgeS005G006082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F01LogP2 := by
  have hBridge1 : q11EdgeS005G006082F01LogP2 = N3.frac (5794585839019818631232051715703909190736481) (1740352133383217815762282106579430353354001750625) := by simp only [q11EdgeS005G006082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F01LogP1 = N3.frac (2407194599325077131441) (1319224064889364355535025) := by simp only [q11EdgeS005G006082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge10 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge9.trans hBridge8
  have hInt11 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1740352133383217815762282106579430353354001750625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2407194599325077131441 : Int) * (2407194599325077131441 : Int) * (1740352133383217815762282106579430353354001750625 : Int) = (5794585839019818631232051715703909190736481 : Int) * 1319224064889364355535025 * 1319224064889364355535025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F01LogP1 * (q11EdgeS005G006082F01LogY ^ 2)) = N3.frac (5794585839019818631232051715703909190736481) (1740352133383217815762282106579430353354001750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1740352133383217815762282106579430353354001750625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1740352133383217815762282106579430353354001750625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5794585839019818631232051715703909190736481 : Int) * 1740352133383217815762282106579430353354001750625 = (5794585839019818631232051715703909190736481 : Int) * 1740352133383217815762282106579430353354001750625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F01LogP1 * (q11EdgeS005G006082F01LogY ^ 2)) = q11EdgeS005G006082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 1 q11EdgeS005G006082F01LogP1 q11EdgeS005G006082F01LogP2 q11EdgeS005G006082F01LogP1_exact hBridge19
theorem q11EdgeS005G006082F01LogP3_exact : (q11EdgeS005G006082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F01LogP3 := by
  have hBridge1 : q11EdgeS005G006082F01LogP3 = N3.frac (13948695737014078205498570453520136070485307147300689973630799121) (2295914415740685829817492439259484220480893536673390618416698758503140625) := by simp only [q11EdgeS005G006082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F01LogP2 = N3.frac (5794585839019818631232051715703909190736481) (1740352133383217815762282106579430353354001750625) := by simp only [q11EdgeS005G006082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge10 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge9.trans hBridge8
  have hInt11 : (1740352133383217815762282106579430353354001750625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2295914415740685829817492439259484220480893536673390618416698758503140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5794585839019818631232051715703909190736481 : Int) * (2407194599325077131441 : Int) * (2295914415740685829817492439259484220480893536673390618416698758503140625 : Int) = (13948695737014078205498570453520136070485307147300689973630799121 : Int) * 1740352133383217815762282106579430353354001750625 * 1319224064889364355535025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F01LogP2 * (q11EdgeS005G006082F01LogY ^ 2)) = N3.frac (13948695737014078205498570453520136070485307147300689973630799121) (2295914415740685829817492439259484220480893536673390618416698758503140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2295914415740685829817492439259484220480893536673390618416698758503140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2295914415740685829817492439259484220480893536673390618416698758503140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13948695737014078205498570453520136070485307147300689973630799121 : Int) * 2295914415740685829817492439259484220480893536673390618416698758503140625 = (13948695737014078205498570453520136070485307147300689973630799121 : Int) * 2295914415740685829817492439259484220480893536673390618416698758503140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F01LogP2 * (q11EdgeS005G006082F01LogY ^ 2)) = q11EdgeS005G006082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 2 q11EdgeS005G006082F01LogP2 q11EdgeS005G006082F01LogP3 q11EdgeS005G006082F01LogP2_exact hBridge19
theorem q11EdgeS005G006082F01LogP4_exact : (q11EdgeS005G006082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F01LogP4 := by
  have hBridge1 : q11EdgeS005G006082F01LogP4 = N3.frac (33577225045769015440771612767610964282873878928363675765679835207033117588863184263361) (3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625) := by simp only [q11EdgeS005G006082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F01LogP3 = N3.frac (13948695737014078205498570453520136070485307147300689973630799121) (2295914415740685829817492439259484220480893536673390618416698758503140625) := by simp only [q11EdgeS005G006082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge10 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge9.trans hBridge8
  have hInt11 : (2295914415740685829817492439259484220480893536673390618416698758503140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13948695737014078205498570453520136070485307147300689973630799121 : Int) * (2407194599325077131441 : Int) * (3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625 : Int) = (33577225045769015440771612767610964282873878928363675765679835207033117588863184263361 : Int) * 2295914415740685829817492439259484220480893536673390618416698758503140625 * 1319224064889364355535025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F01LogP3 * (q11EdgeS005G006082F01LogY ^ 2)) = N3.frac (33577225045769015440771612767610964282873878928363675765679835207033117588863184263361) (3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33577225045769015440771612767610964282873878928363675765679835207033117588863184263361 : Int) * 3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625 = (33577225045769015440771612767610964282873878928363675765679835207033117588863184263361 : Int) * 3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F01LogP3 * (q11EdgeS005G006082F01LogY ^ 2)) = q11EdgeS005G006082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 3 q11EdgeS005G006082F01LogP3 q11EdgeS005G006082F01LogP4 q11EdgeS005G006082F01LogP3_exact hBridge19
theorem q11EdgeS005G006082F01LogP5_exact : (q11EdgeS005G006082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F01LogP5 := by
  have hBridge1 : q11EdgeS005G006082F01LogP5 = N3.frac (80826914790497889770200522120077427469034132778273496456552887723509977580363283922779279135785406557433201) (3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625) := by simp only [q11EdgeS005G006082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F01LogP4 = N3.frac (33577225045769015440771612767610964282873878928363675765679835207033117588863184263361) (3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625) := by simp only [q11EdgeS005G006082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge10 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge9.trans hBridge8
  have hInt11 : (3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33577225045769015440771612767610964282873878928363675765679835207033117588863184263361 : Int) * (2407194599325077131441 : Int) * (3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625 : Int) = (80826914790497889770200522120077427469034132778273496456552887723509977580363283922779279135785406557433201 : Int) * 3028825548171517575277833264584104290944168159497076627417139539126166960279840680695564687890625 * 1319224064889364355535025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F01LogP4 * (q11EdgeS005G006082F01LogY ^ 2)) = N3.frac (80826914790497889770200522120077427469034132778273496456552887723509977580363283922779279135785406557433201) (3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80826914790497889770200522120077427469034132778273496456552887723509977580363283922779279135785406557433201 : Int) * 3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625 = (80826914790497889770200522120077427469034132778273496456552887723509977580363283922779279135785406557433201 : Int) * 3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F01LogP4 * (q11EdgeS005G006082F01LogY ^ 2)) = q11EdgeS005G006082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 4 q11EdgeS005G006082F01LogP4 q11EdgeS005G006082F01LogP5 q11EdgeS005G006082F01LogP4_exact hBridge19
theorem q11EdgeS005G006082F01LogP6_exact : (q11EdgeS005G006082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F01LogP6 := by
  have hBridge1 : q11EdgeS005G006082F01LogP6 = N3.frac (194566112763794718379045237485091017279428442044957177953538009402540114182325153764584532193071740105727326244721734997054372641) (5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625) := by simp only [q11EdgeS005G006082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F01LogP5 = N3.frac (80826914790497889770200522120077427469034132778273496456552887723509977580363283922779279135785406557433201) (3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625) := by simp only [q11EdgeS005G006082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge10 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge9.trans hBridge8
  have hInt11 : (3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (80826914790497889770200522120077427469034132778273496456552887723509977580363283922779279135785406557433201 : Int) * (2407194599325077131441 : Int) * (5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625 : Int) = (194566112763794718379045237485091017279428442044957177953538009402540114182325153764584532193071740105727326244721734997054372641 : Int) * 3995699551499586666383029675037629650366612914823536478985710894724452030826693824232297798747255500195766510810556640625 * 1319224064889364355535025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F01LogP5 * (q11EdgeS005G006082F01LogY ^ 2)) = N3.frac (194566112763794718379045237485091017279428442044957177953538009402540114182325153764584532193071740105727326244721734997054372641) (5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (194566112763794718379045237485091017279428442044957177953538009402540114182325153764584532193071740105727326244721734997054372641 : Int) * 5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625 = (194566112763794718379045237485091017279428442044957177953538009402540114182325153764584532193071740105727326244721734997054372641 : Int) * 5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F01LogP5 * (q11EdgeS005G006082F01LogY ^ 2)) = q11EdgeS005G006082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01LogY ^ 2) 5 q11EdgeS005G006082F01LogP5 q11EdgeS005G006082F01LogP6 q11EdgeS005G006082F01LogP5_exact hBridge19
def q11EdgeS005G006082F01LogPositive : QI := ⟨((595090517559 : Rat) / 274877906944), ((1190181035119 : Rat) / 549755813888)⟩
theorem q11EdgeS005G006082F01LogPositive_exact : logPos q11EdgeS005G006082F01LogArgument q11EdgeS005G006082F01LogK = q11EdgeS005G006082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082F01LogArgument q11EdgeS005G006082F01LogK q11EdgeS005G006082F01LogDown q11EdgeS005G006082F01LogUp q11EdgeS005G006082F01LogY q11EdgeS005G006082F01LogH0 q11EdgeS005G006082F01LogP6 q11EdgeS005G006082F01LogPositive
    q11EdgeS005G006082F01LogDown_exact q11EdgeS005G006082F01LogUp_exact q11EdgeS005G006082F01LogY_exact q11EdgeS005G006082F01LogH0_exact q11EdgeS005G006082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F01LogDown = N3.frac (598818983367) (549755813888) := by simp only [q11EdgeS005G006082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F01LogUp = N3.frac (1197637966735) (1099511627776) := by simp only [q11EdgeS005G006082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F01LogY = N3.frac (49063169479) (1148574797255) := by simp only [q11EdgeS005G006082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082F01LogH0 = N3.frac (2770705850160666956545600607526607597482279393036899613746122488719636510165854465022172290501112467853557122811631386246588) (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125) := by simp only [q11EdgeS005G006082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F01LogP6 = N3.frac (194566112763794718379045237485091017279428442044957177953538009402540114182325153764584532193071740105727326244721734997054372641) (5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625) := by simp only [q11EdgeS005G006082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (598818983367 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1148574797255 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1148574797255 ≤ (49063169479 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G006082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49063169479 : Int) * (2770705850160666956545600607526607597482279393036899613746122488719636510165854465022172290501112467853557122811631386246588 : Int) * (3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 : Int) = (135939610702889582268671930998923311557202087559798658249935645743144791813543424016231716581593702848339012469514687695892056729487652 : Int) * 1148574797255 * 2769019789189213559803439564801077347704062749972710779937097650044045257362898820192982374531848061635666191991715751953125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0) = N3.frac (135939610702889582268671930998923311557202087559798658249935645743144791813543424016231716581593702848339012469514687695892056729487652) (3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (135939610702889582268671930998923311557202087559798658249935645743144791813543424016231716581593702848339012469514687695892056729487652 : Int) * (3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 : Int) = (271879221405779164537343861997846623114404175119597316499871291486289583627086848032463433163187405696678024939029375391784113458975304 : Int) * 1 * 3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) = N3.frac (271879221405779164537343861997846623114404175119597316499871291486289583627086848032463433163187405696678024939029375391784113458975304) (3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6054393893571392560484123032782002454360014962818625790607813205175236473766656529047851337787327671782621900886837385413700708623496702210782553529052734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49063169479 : Int) * (194566112763794718379045237485091017279428442044957177953538009402540114182325153764584532193071740105727326244721734997054372641 : Int) * (6054393893571392560484123032782002454360014962818625790607813205175236473766656529047851337787327671782621900886837385413700708623496702210782553529052734375 : Int) = (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039 : Int) * 1148574797255 * 5271223004405894772877050919391150866350823726022577648873881658673028197052659461062006199685501275075269717713163096157371211326837988525390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) = N3.frac (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039) (6054393893571392560484123032782002454360014962818625790607813205175236473766656529047851337787327671782621900886837385413700708623496702210782553529052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1148574797255 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (49063169479 : Int) * (49063169479 : Int) * (1319224064889364355535025 : Int) = (2407194599325077131441 : Int) * 1148574797255 * 1148574797255 := by decide +kernel
  have hBridge36 : (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) = N3.frac (2407194599325077131441) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G006082F01LogY ^ 2) = (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogY) := pow_two q11EdgeS005G006082F01LogY
  have hBridge38 : (q11EdgeS005G006082F01LogY ^ 2) = N3.frac (2407194599325077131441) (1319224064889364355535025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1319224064889364355535025 - (2407194599325077131441 : Int) * 1) * (1319224064889364355535025 : Int) = (1316816870290039278403584 : Int) * 1 * 1319224064889364355535025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2)) = N3.frac (1316816870290039278403584) (1319224064889364355535025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6054393893571392560484123032782002454360014962818625790607813205175236473766656529047851337787327671782621900886837385413700708623496702210782553529052734375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1319224064889364355535025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6043346411441043439467104042087516331110842467411853769918852080485213877214285513947774324774225590055110259924641060168972526082430736469380300800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1316816870290039278403584 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039 : Int) * 1319224064889364355535025 * (6043346411441043439467104042087516331110842467411853769918852080485213877214285513947774324774225590055110259924641060168972526082430736469380300800000000000 : Int) = (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039 : Int) * 6054393893571392560484123032782002454360014962818625790607813205175236473766656529047851337787327671782621900886837385413700708623496702210782553529052734375 * (1316816870290039278403584 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))) = N3.frac (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039) (6043346411441043439467104042087516331110842467411853769918852080485213877214285513947774324774225590055110259924641060168972526082430736469380300800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6043346411441043439467104042087516331110842467411853769918852080485213877214285513947774324774225590055110259924641060168972526082430736469380300800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3021673205720521719733552021043758165555421233705926884959426040242606938607142756973887162387112795027555129962320530084486263041215368234690150400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039 : Int) * (3021673205720521719733552021043758165555421233705926884959426040242606938607142756973887162387112795027555129962320530084486263041215368234690150400000000000 : Int) = (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039 : Int) * 1 * 6043346411441043439467104042087516331110842467411853769918852080485213877214285513947774324774225590055110259924641060168972526082430736469380300800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2)))) = N3.frac (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039) (3021673205720521719733552021043758165555421233705926884959426040242606938607142756973887162387112795027555129962320530084486263041215368234690150400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G006082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G006082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G006082F01LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G006082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1197637966735 : Int) * 549755813888 - (598818983367 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G006082F01LogUp - q11EdgeS005G006082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1197637966734 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (598818983367 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1197637966734 : Int) = (1 : Int) * 1099511627776 * (598818983367 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G006082F01LogUp - q11EdgeS005G006082F01LogDown) / q11EdgeS005G006082F01LogDown) = N3.frac (1) (1197637966734) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3021673205720521719733552021043758165555421233705926884959426040242606938607142756973887162387112795027555129962320530084486263041215368234690150400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (63455137320130956114404592441918921476663845907824464584147946845094745710749997896451630410129368695578657729208731131774211523865522732928493158400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((271879221405779164537343861997846623114404175119597316499871291486289583627086848032463433163187405696678024939029375391784113458975304 : Int) * 3021673205720521719733552021043758165555421233705926884959426040242606938607142756973887162387112795027555129962320530084486263041215368234690150400000000000 - (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039 : Int) * 3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875) * (63455137320130956114404592441918921476663845907824464584147946845094745710749997896451630410129368695578657729208731131774211523865522732928493158400000000000 : Int) = (5424471900431072110847617739797048787713795813486186987429871701566633354360150177336663958680508541367471835060274041482955668694671771933594969980907590477 : Int) * 3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 * 3021673205720521719733552021043758165555421233705926884959426040242606938607142756973887162387112795027555129962320530084486263041215368234690150400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))))) = N3.frac (5424471900431072110847617739797048787713795813486186987429871701566633354360150177336663958680508541367471835060274041482955668694671771933594969980907590477) (63455137320130956114404592441918921476663845907824464584147946845094745710749997896451630410129368695578657729208731131774211523865522732928493158400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G006082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (63455137320130956114404592441918921476663845907824464584147946845094745710749997896451630410129368695578657729208731131774211523865522732928493158400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((5424471900431072110847617739797048787713795813486186987429871701566633354360150177336663958680508541367471835060274041482955668694671771933594969980907590477 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 63455137320130956114404592441918921476663845907824464584147946845094745710749997896451630410129368695578657729208731131774211523865522732928493158400000000000) * (619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 : Int) = (1341559770282323046850726336363420645655614725320388485324490968023904627045664642824134045898563247363783153812040785485502242857862846995465733524686964793208659941 : Int) * 63455137320130956114404592441918921476663845907824464584147946845094745710749997896451630410129368695578657729208731131774211523865522732928493158400000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))))) + ((q11EdgeS005G006082F01LogK : Rat) * L2.lo)) = N3.frac (1341559770282323046850726336363420645655614725320388485324490968023904627045664642824134045898563247363783153812040785485502242857862846995465733524686964793208659941) (619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3021673205720521719733552021043758165555421233705926884959426040242606938607142756973887162387112795027555129962320530084486263041215368234690150400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((271879221405779164537343861997846623114404175119597316499871291486289583627086848032463433163187405696678024939029375391784113458975304 : Int) * 3021673205720521719733552021043758165555421233705926884959426040242606938607142756973887162387112795027555129962320530084486263041215368234690150400000000000 + (9546030165400285362996172648938824316521115152304663359231997742985121155223430525436545771010610334412741186106307113355404250663403824039 : Int) * 3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875) * (12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000 : Int) = (1084894380086214502356176937321806806710609413783361656263341619672498888420811076542350495612918121940478843501181617363617097031914106572114699568773640023 : Int) * 3180426342963083805284132415793042849044767012789704040849004855052476223295635808362233430801705862933650040143742824439150417138671875 * 3021673205720521719733552021043758165555421233705926884959426040242606938607142756973887162387112795027555129962320530084486263041215368234690150400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))))) = N3.frac (1084894380086214502356176937321806806710609413783361656263341619672498888420811076542350495612918121940478843501181617363617097031914106572114699568773640023) (12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1197637966734 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1084894380086214502356176937321806806710609413783361656263341619672498888420811076542350495612918121940478843501181617363617097031914106572114699568773640023 : Int) * 1197637966734 + (1 : Int) * 12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000) * (12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000 : Int) = (1084894380096811216736095152830366384476283764670905075732817609068641840315382213118639348276340039734853597046732345540355201328642015873359095088773640023 : Int) * 12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000 * 1197637966734 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))))) + ((q11EdgeS005G006082F01LogUp - q11EdgeS005G006082F01LogDown) / q11EdgeS005G006082F01LogDown)) = N3.frac (1084894380096811216736095152830366384476283764670905075732817609068641840315382213118639348276340039734853597046732345540355201328642015873359095088773640023) (12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G006082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1084894380096811216736095152830366384476283764670905075732817609068641840315382213118639348276340039734853597046732345540355201328642015873359095088773640023 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000) * (619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 : Int) = (1341559770282840468462281252733686036310017428320330820829024248116678545414504532753741633982874200986792441325749533457236191208801953448869279814086937233021018139 : Int) * 12691027464026191222880918488383784295332769181564892916829589369018949142149999579290326082025873739115731545841746226354842304773104546585698631680000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))))) + ((q11EdgeS005G006082F01LogUp - q11EdgeS005G006082F01LogDown) / q11EdgeS005G006082F01LogDown)) + ((q11EdgeS005G006082F01LogK : Rat) * L2.hi)) = N3.frac (1341559770282840468462281252733686036310017428320330820829024248116678545414504532753741633982874200986792441325749533457236191208801953448869279814086937233021018139) (619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2380362070236 : Int) * 619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 ≤ (1341559770282323046850726336363420645655614725320388485324490968023904627045664642824134045898563247363783153812040785485502242857862846995465733524686964793208659941 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1341559770282323046850726336363420645655614725320388485324490968023904627045664642824134045898563247363783153812040785485502242857862846995465733524686964793208659941 : Int) * 1099511627776 < ((2380362070236 : Int)+1) * 619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))))) + ((q11EdgeS005G006082F01LogK : Rat) * L2.lo))) = N3.frac (2380362070236) 1099511627776 := root129_rdn_cert (2380362070236 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2380362070238 : Int)-1) * 619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 < (1341559770282840468462281252733686036310017428320330820829024248116678545414504532753741633982874200986792441325749533457236191208801953448869279814086937233021018139 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1341559770282840468462281252733686036310017428320330820829024248116678545414504532753741633982874200986792441325749533457236191208801953448869279814086937233021018139 : Int) * 1099511627776 ≤ (2380362070238 : Int) * 619679075391903868304732348065614467545545370193598286954569793409128376081542948207535453223919616167760329386804014958732534412749245438754816000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))))) + ((q11EdgeS005G006082F01LogUp - q11EdgeS005G006082F01LogDown) / q11EdgeS005G006082F01LogDown)) + ((q11EdgeS005G006082F01LogK : Rat) * L2.hi))) = N3.frac (2380362070238) 1099511627776 := root129_rup_cert (2380362070238 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G006082F01LogPositive.lo = N3.frac (595090517559) (274877906944) := by simp only [q11EdgeS005G006082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G006082F01LogPositive.hi = N3.frac (1190181035119) (549755813888) := by simp only [q11EdgeS005G006082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2380362070236 : Int) * 274877906944 = (595090517559 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))))) + ((q11EdgeS005G006082F01LogK : Rat) * L2.lo))) = q11EdgeS005G006082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2380362070238 : Int) * 549755813888 = (1190181035119 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082F01LogY * q11EdgeS005G006082F01LogP6) / ((1 : Rat) - (q11EdgeS005G006082F01LogY ^ 2))))) + ((q11EdgeS005G006082F01LogUp - q11EdgeS005G006082F01LogDown) / q11EdgeS005G006082F01LogDown)) + ((q11EdgeS005G006082F01LogK : Rat) * L2.hi))) = q11EdgeS005G006082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G006082F01LogValue : QI := ⟨((595090517559 : Rat) / 274877906944), ((1190181035119 : Rat) / 549755813888)⟩
theorem q11EdgeS005G006082F01LogValue_exact : logI q11EdgeS005G006082F01LogArgument = q11EdgeS005G006082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082F01LogArgument q11EdgeS005G006082F01LogK q11EdgeS005G006082F01LogPositive q11EdgeS005G006082F01LogValue q11EdgeS005G006082F01LogK_exact q11EdgeS005G006082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F01LogArgument = N3.frac (756065427849079709738736313272564891385910441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (756065427849079709738736313272564891385910441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F01LogPositive.lo = N3.frac (595090517559) (274877906944) := by simp only [q11EdgeS005G006082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082F01LogPositive.hi = N3.frac (1190181035119) (549755813888) := by simp only [q11EdgeS005G006082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082F01LogValue.lo = N3.frac (595090517559) (274877906944) := by simp only [q11EdgeS005G006082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082F01LogValue.hi = N3.frac (1190181035119) (549755813888) := by simp only [q11EdgeS005G006082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (595090517559 : Int) * 274877906944 = (595090517559 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082F01LogPositive.lo = q11EdgeS005G006082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1190181035119 : Int) * 549755813888 = (1190181035119 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082F01LogPositive.hi = q11EdgeS005G006082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082F01AtanMagnitude : Rat := ((25356067752679413355021 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082F01AtanReduced : Rat := ((10636505815850000000000 : Rat) / 25356067752679413355021)
def q11EdgeS005G006082F01AtanRatio : Rat := ((-4083056120979413355021 : Rat) / 61348641321208826710042)
def q11EdgeS005G006082F01AtanDown : Rat := ((-36588973979 : Rat) / 549755813888)
def q11EdgeS005G006082F01AtanUp : Rat := ((-73177947957 : Rat) / 1099511627776)
def q11EdgeS005G006082F01AtanIndex : Nat := 2
theorem q11EdgeS005G006082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082F01AtanArgument = q11EdgeS005G006082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082F01AtanArgument = N3.frac (25356067752679413355021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (25356067752679413355021 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082F01AtanMagnitude = N3.frac (25356067752679413355021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25356067752679413355021 : Int) * 10636505815850000000000 = (25356067752679413355021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082F01AtanArgument = q11EdgeS005G006082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082F01AtanMagnitude = q11EdgeS005G006082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G006082F01AtanMagnitude = N3.frac (25356067752679413355021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 10636505815850000000000 < (25356067752679413355021 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 10636505815850000000000 * (25356067752679413355021 : Int) = (10636505815850000000000 : Int) * 1 * (25356067752679413355021 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G006082F01AtanMagnitude) = N3.frac (10636505815850000000000) (25356067752679413355021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G006082F01AtanReduced = N3.frac (10636505815850000000000) (25356067752679413355021) := by simp only [q11EdgeS005G006082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (10636505815850000000000 : Int) * 25356067752679413355021 = (10636505815850000000000 : Int) * 25356067752679413355021 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G006082F01AtanMagnitude) = q11EdgeS005G006082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G006082F01AtanIndex_exact : atIdx q11EdgeS005G006082F01AtanReduced = q11EdgeS005G006082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G006082F01AtanReduced = N3.frac (10636505815850000000000) (25356067752679413355021) := by simp only [q11EdgeS005G006082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (25356067752679413355021 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 25356067752679413355021 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (25356067752679413355021 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 25356067752679413355021 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (25356067752679413355021 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (10636505815850000000000 : Int) * 8 < (5 : Int) * 25356067752679413355021 := by decide +kernel
  have hBridge37 : q11EdgeS005G006082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G006082F01AtanIndex]
theorem q11EdgeS005G006082F01AtanRatio_exact : (q11EdgeS005G006082F01AtanReduced - (q11EdgeS005G006082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082F01AtanReduced * ((q11EdgeS005G006082F01AtanIndex : Rat) / 4)) = q11EdgeS005G006082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G006082F01AtanReduced = N3.frac (10636505815850000000000) (25356067752679413355021) := by simp only [q11EdgeS005G006082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G006082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G006082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G006082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50712135505358826710042 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10636505815850000000000 : Int) * 2 - (1 : Int) * 25356067752679413355021) * (50712135505358826710042 : Int) = (-4083056120979413355021 : Int) * 25356067752679413355021 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082F01AtanReduced - ((q11EdgeS005G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4083056120979413355021) (50712135505358826710042) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10636505815850000000000 : Int) * (1 : Int) * (25356067752679413355021 : Int) = (5318252907925000000000 : Int) * 25356067752679413355021 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F01AtanReduced * ((q11EdgeS005G006082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5318252907925000000000) (25356067752679413355021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 25356067752679413355021 + (5318252907925000000000 : Int) * 1) * (25356067752679413355021 : Int) = (30674320660604413355021 : Int) * 1 * 25356067752679413355021 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082F01AtanReduced * ((q11EdgeS005G006082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (30674320660604413355021) (25356067752679413355021) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50712135505358826710042 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (25356067752679413355021 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61348641321208826710042 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30674320660604413355021 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4083056120979413355021 : Int) * 25356067752679413355021 * (61348641321208826710042 : Int) = (-4083056120979413355021 : Int) * 50712135505358826710042 * (30674320660604413355021 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082F01AtanReduced - ((q11EdgeS005G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F01AtanReduced * ((q11EdgeS005G006082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4083056120979413355021) (61348641321208826710042) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082F01AtanRatio = N3.frac (-4083056120979413355021) (61348641321208826710042) := by simp only [q11EdgeS005G006082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (61348641321208826710042 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (61348641321208826710042 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-4083056120979413355021 : Int) * 61348641321208826710042 = (-4083056120979413355021 : Int) * 61348641321208826710042 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082F01AtanReduced - ((q11EdgeS005G006082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F01AtanReduced * ((q11EdgeS005G006082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082F01AtanDown_exact : rdn q11EdgeS005G006082F01AtanRatio = q11EdgeS005G006082F01AtanDown := by
  have hBridge1 : q11EdgeS005G006082F01AtanRatio = N3.frac (-4083056120979413355021) (61348641321208826710042) := by simp only [q11EdgeS005G006082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (61348641321208826710042 : Nat) := by decide +kernel
  have hInt3 : (-73177947958 : Int) * 61348641321208826710042 ≤ (-4083056120979413355021 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4083056120979413355021 : Int) * 1099511627776 < ((-73177947958 : Int)+1) * 61348641321208826710042 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082F01AtanRatio) = N3.frac (-73177947958) 1099511627776 := root129_rdn_cert (-73177947958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73177947958 : Int) * 549755813888 = (-36588973979 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082F01AtanRatio) = q11EdgeS005G006082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082F01AtanUp_exact : rup q11EdgeS005G006082F01AtanRatio = q11EdgeS005G006082F01AtanUp := by
  have hBridge1 : q11EdgeS005G006082F01AtanRatio = N3.frac (-4083056120979413355021) (61348641321208826710042) := by simp only [q11EdgeS005G006082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (61348641321208826710042 : Nat) := by decide +kernel
  have hInt3 : ((-73177947957 : Int)-1) * 61348641321208826710042 < (-4083056120979413355021 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4083056120979413355021 : Int) * 1099511627776 ≤ (-73177947957 : Int) * 61348641321208826710042 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082F01AtanRatio) = N3.frac (-73177947957) 1099511627776 := root129_rup_cert (-73177947957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F01AtanUp = N3.frac (-73177947957) (1099511627776) := by simp only [q11EdgeS005G006082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73177947957 : Int) * 1099511627776 = (-73177947957 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082F01AtanRatio) = q11EdgeS005G006082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082F01AtanH0 : Rat := ((8724921548508345484676167773020476221697940186606247374140587852901112178198086677166688444883051674956511235034945016157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G006082F01AtanH1 : Rat := ((9611440976996197625351769729366673557957310874450446113816027739509597660790191783642062256011483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G006082F01AtanH2 : Rat := ((19071316668580675157415566072423618341407231893959036633271153652743951917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G006082F01AtanH3 : Rat := ((9011999071395593364544747723066959259567068833359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G006082F01AtanH4 : Rat := ((3312497226788706778610015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G006082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F01AtanP1 : Rat := ((1338753016835939092441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G006082F01AtanP2 : Rat := ((1792259640087328219094177270383082743338481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G006082F01AtanP3 : Rat := ((2399393000120205053647473062218074852533550204474874345611522121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G006082F01AtanP4 : Rat := ((3212194617485959285038768779276093706926618196081255593840888041297476508981335387361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G006082F01AtanP5 : Rat := ((4300335234823493383783933333978094349694733423020168957538841273212435688187616478558441519894791522038201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G006082F01AtanP6 : Rat := ((5757086769025838328587191921271618426229278588242740563771609067261928325203163548300048300239896092940096726699730794472338641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G006082F01AtanH6_exact : hsum (-q11EdgeS005G006082F01AtanDown ^ 2) 6 0 = q11EdgeS005G006082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge8 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (-1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082F01AtanH5_exact : hsum (-q11EdgeS005G006082F01AtanDown ^ 2) 5 1 = q11EdgeS005G006082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge8 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (-1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1338753016835939092441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH6)) = q11EdgeS005G006082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F01AtanDown ^ 2) 5 0 q11EdgeS005G006082F01AtanH6 q11EdgeS005G006082F01AtanH5 q11EdgeS005G006082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3fe44b97bf9d4512 : q11EdgeS005G006082F01AtanH4 = N3.frac (3312497226788706778610015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanH4_exact : hsum (-q11EdgeS005G006082F01AtanDown ^ 2) 4 2 = q11EdgeS005G006082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge8 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (-1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F01AtanH4 = N3.frac (3312497226788706778610015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3fe44b97bf9d4512
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1338753016835939092441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1338753016835939092441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH5) = N3.frac (-1338753016835939092441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1338753016835939092441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312497226788706778610015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH5)) = N3.frac (3312497226788706778610015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312497226788706778610015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312497226788706778610015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH5)) = q11EdgeS005G006082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F01AtanDown ^ 2) 4 1 q11EdgeS005G006082F01AtanH5 q11EdgeS005G006082F01AtanH4 q11EdgeS005G006082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d7f3836ae30d6dd : q11EdgeS005G006082F01AtanH3 = N3.frac (9011999071395593364544747723066959259567068833359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanH3_exact : hsum (-q11EdgeS005G006082F01AtanDown ^ 2) 3 3 = q11EdgeS005G006082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge8 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (-1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F01AtanH3 = N3.frac (9011999071395593364544747723066959259567068833359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6d7f3836ae30d6dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F01AtanH4 = N3.frac (3312497226788706778610015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3fe44b97bf9d4512
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1338753016835939092441 : Int) * (3312497226788706778610015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4434615655624063120078882766434560650573396615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH4) = N3.frac (-4434615655624063120078882766434560650573396615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4434615655624063120078882766434560650573396615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9011999071395593364544747723066959259567068833359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH4)) = N3.frac (9011999071395593364544747723066959259567068833359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9011999071395593364544747723066959259567068833359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9011999071395593364544747723066959259567068833359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH4)) = q11EdgeS005G006082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F01AtanDown ^ 2) 3 2 q11EdgeS005G006082F01AtanH4 q11EdgeS005G006082F01AtanH3 q11EdgeS005G006082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41c81a9840b07c33 : q11EdgeS005G006082F01AtanH2 = N3.frac (19071316668580675157415566072423618341407231893959036633271153652743951917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanH2_exact : hsum (-q11EdgeS005G006082F01AtanDown ^ 2) 2 4 = q11EdgeS005G006082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge8 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (-1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F01AtanH2 = N3.frac (19071316668580675157415566072423618341407231893959036633271153652743951917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41c81a9840b07c33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F01AtanH3 = N3.frac (9011999071395593364544747723066959259567068833359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6d7f3836ae30d6dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1338753016835939092441 : Int) * (9011999071395593364544747723066959259567068833359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12064840944553532270715435561659242557448435379454979527872699125539319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH3) = N3.frac (-12064840944553532270715435561659242557448435379454979527872699125539319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12064840944553532270715435561659242557448435379454979527872699125539319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19071316668580675157415566072423618341407231893959036633271153652743951917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH3)) = N3.frac (19071316668580675157415566072423618341407231893959036633271153652743951917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19071316668580675157415566072423618341407231893959036633271153652743951917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19071316668580675157415566072423618341407231893959036633271153652743951917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH3)) = q11EdgeS005G006082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F01AtanDown ^ 2) 2 3 q11EdgeS005G006082F01AtanH3 q11EdgeS005G006082F01AtanH2 q11EdgeS005G006082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6ce1906e4f879e6d : q11EdgeS005G006082F01AtanH1 = N3.frac (9611440976996197625351769729366673557957310874450446113816027739509597660790191783642062256011483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanH1_exact : hsum (-q11EdgeS005G006082F01AtanDown ^ 2) 1 5 = q11EdgeS005G006082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge8 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (-1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F01AtanH1 = N3.frac (9611440976996197625351769729366673557957310874450446113816027739509597660790191783642062256011483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ce1906e4f879e6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F01AtanH2 = N3.frac (19071316668580675157415566072423618341407231893959036633271153652743951917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41c81a9840b07c33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1338753016835939092441 : Int) * (19071316668580675157415566072423618341407231893959036633271153652743951917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-25531782725095910453894609015485396597859919775858375593476389532057742634182572906848722159397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH2) = N3.frac (-25531782725095910453894609015485396597859919775858375593476389532057742634182572906848722159397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-25531782725095910453894609015485396597859919775858375593476389532057742634182572906848722159397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9611440976996197625351769729366673557957310874450446113816027739509597660790191783642062256011483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH2)) = N3.frac (9611440976996197625351769729366673557957310874450446113816027739509597660790191783642062256011483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9611440976996197625351769729366673557957310874450446113816027739509597660790191783642062256011483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9611440976996197625351769729366673557957310874450446113816027739509597660790191783642062256011483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH2)) = q11EdgeS005G006082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F01AtanDown ^ 2) 1 4 q11EdgeS005G006082F01AtanH2 q11EdgeS005G006082F01AtanH1 q11EdgeS005G006082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7200d0d07ecac03f : q11EdgeS005G006082F01AtanH0 = N3.frac (8724921548508345484676167773020476221697940186606247374140587852901112178198086677166688444883051674956511235034945016157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanH0_exact : hsum (-q11EdgeS005G006082F01AtanDown ^ 2) 0 6 = q11EdgeS005G006082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge8 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (-1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F01AtanH0 = N3.frac (8724921548508345484676167773020476221697940186606247374140587852901112178198086677166688444883051674956511235034945016157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7200d0d07ecac03f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F01AtanH1 = N3.frac (9611440976996197625351769729366673557957310874450446113816027739509597660790191783642062256011483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ce1906e4f879e6d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1338753016835939092441 : Int) * (9611440976996197625351769729366673557957310874450446113816027739509597660790191783642062256011483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12867345604094225438832159587371575716542794012170078943625692424419081849134748020539239800227217548766588095494500003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH1) = N3.frac (-12867345604094225438832159587371575716542794012170078943625692424419081849134748020539239800227217548766588095494500003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12867345604094225438832159587371575716542794012170078943625692424419081849134748020539239800227217548766588095494500003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8724921548508345484676167773020476221697940186606247374140587852901112178198086677166688444883051674956511235034945016157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH1)) = N3.frac (8724921548508345484676167773020476221697940186606247374140587852901112178198086677166688444883051674956511235034945016157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8724921548508345484676167773020476221697940186606247374140587852901112178198086677166688444883051674956511235034945016157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8724921548508345484676167773020476221697940186606247374140587852901112178198086677166688444883051674956511235034945016157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F01AtanDown ^ 2)) * q11EdgeS005G006082F01AtanH1)) = q11EdgeS005G006082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F01AtanDown ^ 2) 0 5 q11EdgeS005G006082F01AtanH1 q11EdgeS005G006082F01AtanH0 q11EdgeS005G006082F01AtanH1_exact hBridge33
theorem q11EdgeS005G006082F01AtanP0_exact : (q11EdgeS005G006082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G006082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e74bcc5170e1e2b6 : q11EdgeS005G006082F01AtanP1 = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanP1_exact : (q11EdgeS005G006082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G006082F01AtanP1 = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e74bcc5170e1e2b6
  have hBridge2 : q11EdgeS005G006082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge10 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1338753016835939092441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F01AtanP0 * (q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1338753016835939092441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1338753016835939092441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F01AtanP0 * (q11EdgeS005G006082F01AtanDown ^ 2)) = q11EdgeS005G006082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01AtanDown ^ 2) 0 q11EdgeS005G006082F01AtanP0 q11EdgeS005G006082F01AtanP1 q11EdgeS005G006082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3183faf255272e5e : q11EdgeS005G006082F01AtanP2 = N3.frac (1792259640087328219094177270383082743338481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanP2_exact : (q11EdgeS005G006082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G006082F01AtanP2 = N3.frac (1792259640087328219094177270383082743338481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3183faf255272e5e
  have hBridge2 : q11EdgeS005G006082F01AtanP1 = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e74bcc5170e1e2b6
  have hBridge3 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge10 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1338753016835939092441 : Int) * (1338753016835939092441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1792259640087328219094177270383082743338481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F01AtanP1 * (q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (1792259640087328219094177270383082743338481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1792259640087328219094177270383082743338481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1792259640087328219094177270383082743338481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F01AtanP1 * (q11EdgeS005G006082F01AtanDown ^ 2)) = q11EdgeS005G006082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01AtanDown ^ 2) 1 q11EdgeS005G006082F01AtanP1 q11EdgeS005G006082F01AtanP2 q11EdgeS005G006082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f113aea6974d0637 : q11EdgeS005G006082F01AtanP3 = N3.frac (2399393000120205053647473062218074852533550204474874345611522121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanP3_exact : (q11EdgeS005G006082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G006082F01AtanP3 = N3.frac (2399393000120205053647473062218074852533550204474874345611522121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f113aea6974d0637
  have hBridge2 : q11EdgeS005G006082F01AtanP2 = N3.frac (1792259640087328219094177270383082743338481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3183faf255272e5e
  have hBridge3 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge10 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1792259640087328219094177270383082743338481 : Int) * (1338753016835939092441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2399393000120205053647473062218074852533550204474874345611522121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F01AtanP2 * (q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (2399393000120205053647473062218074852533550204474874345611522121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2399393000120205053647473062218074852533550204474874345611522121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2399393000120205053647473062218074852533550204474874345611522121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F01AtanP2 * (q11EdgeS005G006082F01AtanDown ^ 2)) = q11EdgeS005G006082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01AtanDown ^ 2) 2 q11EdgeS005G006082F01AtanP2 q11EdgeS005G006082F01AtanP3 q11EdgeS005G006082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b26e34d989d58b7f : q11EdgeS005G006082F01AtanP4 = N3.frac (3212194617485959285038768779276093706926618196081255593840888041297476508981335387361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanP4_exact : (q11EdgeS005G006082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G006082F01AtanP4 = N3.frac (3212194617485959285038768779276093706926618196081255593840888041297476508981335387361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b26e34d989d58b7f
  have hBridge2 : q11EdgeS005G006082F01AtanP3 = N3.frac (2399393000120205053647473062218074852533550204474874345611522121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f113aea6974d0637
  have hBridge3 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge10 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2399393000120205053647473062218074852533550204474874345611522121 : Int) * (1338753016835939092441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3212194617485959285038768779276093706926618196081255593840888041297476508981335387361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F01AtanP3 * (q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (3212194617485959285038768779276093706926618196081255593840888041297476508981335387361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3212194617485959285038768779276093706926618196081255593840888041297476508981335387361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3212194617485959285038768779276093706926618196081255593840888041297476508981335387361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F01AtanP3 * (q11EdgeS005G006082F01AtanDown ^ 2)) = q11EdgeS005G006082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01AtanDown ^ 2) 3 q11EdgeS005G006082F01AtanP3 q11EdgeS005G006082F01AtanP4 q11EdgeS005G006082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4bbb636de600e4e0 : q11EdgeS005G006082F01AtanP5 = N3.frac (4300335234823493383783933333978094349694733423020168957538841273212435688187616478558441519894791522038201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanP5_exact : (q11EdgeS005G006082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G006082F01AtanP5 = N3.frac (4300335234823493383783933333978094349694733423020168957538841273212435688187616478558441519894791522038201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4bbb636de600e4e0
  have hBridge2 : q11EdgeS005G006082F01AtanP4 = N3.frac (3212194617485959285038768779276093706926618196081255593840888041297476508981335387361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b26e34d989d58b7f
  have hBridge3 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge10 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3212194617485959285038768779276093706926618196081255593840888041297476508981335387361 : Int) * (1338753016835939092441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4300335234823493383783933333978094349694733423020168957538841273212435688187616478558441519894791522038201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F01AtanP4 * (q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (4300335234823493383783933333978094349694733423020168957538841273212435688187616478558441519894791522038201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4300335234823493383783933333978094349694733423020168957538841273212435688187616478558441519894791522038201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4300335234823493383783933333978094349694733423020168957538841273212435688187616478558441519894791522038201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F01AtanP4 * (q11EdgeS005G006082F01AtanDown ^ 2)) = q11EdgeS005G006082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01AtanDown ^ 2) 4 q11EdgeS005G006082F01AtanP4 q11EdgeS005G006082F01AtanP5 q11EdgeS005G006082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_48d8b35c682a8fb8 : q11EdgeS005G006082F01AtanP6 = N3.frac (5757086769025838328587191921271618426229278588242740563771609067261928325203163548300048300239896092940096726699730794472338641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanP6_exact : (q11EdgeS005G006082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G006082F01AtanP6 = N3.frac (5757086769025838328587191921271618426229278588242740563771609067261928325203163548300048300239896092940096726699730794472338641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_48d8b35c682a8fb8
  have hBridge2 : q11EdgeS005G006082F01AtanP5 = N3.frac (4300335234823493383783933333978094349694733423020168957538841273212435688187616478558441519894791522038201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4bbb636de600e4e0
  have hBridge3 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36588973979 : Int) * (-36588973979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1338753016835939092441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F01AtanDown ^ 2) = (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanDown) := pow_two q11EdgeS005G006082F01AtanDown
  have hBridge10 : (q11EdgeS005G006082F01AtanDown ^ 2) = N3.frac (1338753016835939092441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4300335234823493383783933333978094349694733423020168957538841273212435688187616478558441519894791522038201 : Int) * (1338753016835939092441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5757086769025838328587191921271618426229278588242740563771609067261928325203163548300048300239896092940096726699730794472338641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F01AtanP5 * (q11EdgeS005G006082F01AtanDown ^ 2)) = N3.frac (5757086769025838328587191921271618426229278588242740563771609067261928325203163548300048300239896092940096726699730794472338641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5757086769025838328587191921271618426229278588242740563771609067261928325203163548300048300239896092940096726699730794472338641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5757086769025838328587191921271618426229278588242740563771609067261928325203163548300048300239896092940096726699730794472338641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F01AtanP5 * (q11EdgeS005G006082F01AtanDown ^ 2)) = q11EdgeS005G006082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F01AtanDown ^ 2) 5 q11EdgeS005G006082F01AtanP5 q11EdgeS005G006082F01AtanP6 q11EdgeS005G006082F01AtanP5_exact hBridge19
def q11EdgeS005G006082F01AtanSeries : QI := ⟨((-1254280804764208356548023921486687482768548127630123374156110976506519960224040831323747257828893845726341884010060566740569689385386614508315579389761649251 : Rat) / (45045 * 2 ^ 507)), ((-1254280804747041471546244834610826695037686114998036567148955370167973197661114086189767558511412201805868033452364802965746518936857135422929593296113272221 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G006082F01AtanShifted : QI := ⟨((714913519177532226573472635750747816722054034625394348218969655015813825141082987383516692664269854328010356289658716267335324524497815468443495030859497412332035145912589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((142982703835833877661432439738407239405646411426010943334113759654246520975397115191632798366293604431162175893651514999682073962066707866035349903822625442126959235054743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G006082F01AtanPositive : QI := ⟨((422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353 : Rat) / (859165191650390625 * 2 ^ 507)), ((2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G006082F01AtanValue : QI := ⟨((80649567147 : Rat) / 68719476736), ((645196537177 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_96569a246a56207b : q11EdgeS005G006082F01AtanSeries.lo = N3.frac (-1254280804764208356548023921486687482768548127630123374156110976506519960224040831323747257828893845726341884010060566740569689385386614508315579389761649251) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99b954a276a305f2 : q11EdgeS005G006082F01AtanSeries.hi = N3.frac (-1254280804747041471546244834610826695037686114998036567148955370167973197661114086189767558511412201805868033452364802965746518936857135422929593296113272221) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanSeries_exact : atser q11EdgeS005G006082F01AtanRatio = q11EdgeS005G006082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082F01AtanRatio q11EdgeS005G006082F01AtanDown q11EdgeS005G006082F01AtanUp q11EdgeS005G006082F01AtanH0 q11EdgeS005G006082F01AtanP6 q11EdgeS005G006082F01AtanSeries
    q11EdgeS005G006082F01AtanDown_exact q11EdgeS005G006082F01AtanUp_exact q11EdgeS005G006082F01AtanH0_exact q11EdgeS005G006082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F01AtanDown = N3.frac (-36588973979) (549755813888) := by simp only [q11EdgeS005G006082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F01AtanUp = N3.frac (-73177947957) (1099511627776) := by simp only [q11EdgeS005G006082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F01AtanH0 = N3.frac (8724921548508345484676167773020476221697940186606247374140587852901112178198086677166688444883051674956511235034945016157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7200d0d07ecac03f
  have hBridge7 : q11EdgeS005G006082F01AtanP6 = N3.frac (5757086769025838328587191921271618426229278588242740563771609067261928325203163548300048300239896092940096726699730794472338641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_48d8b35c682a8fb8
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-36588973979 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-36588973979 : Int) * (8724921548508345484676167773020476221697940186606247374140587852901112178198086677166688444883051674956511235034945016157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-319235927507188239203158445888484582709894168685634389491267046437562273148249804538438536955425953433096155535314756351864207578703 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanH0) = N3.frac (-319235927507188239203158445888484582709894168685634389491267046437562273148249804538438536955425953433096155535314756351864207578703) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G006082F01AtanDown) = N3.frac (36588973979) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-36588973979) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (36588973979 : Int) * (5757086769025838328587191921271618426229278588242740563771609067261928325203163548300048300239896092940096726699730794472338641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (210645897986731581783337617040086263188520005353155489823487194261007156268221600957231776941920737602248964738959524585253395570825222539 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G006082F01AtanDown) * q11EdgeS005G006082F01AtanP6) = N3.frac (210645897986731581783337617040086263188520005353155489823487194261007156268221600957231776941920737602248964738959524585253395570825222539) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (210645897986731581783337617040086263188520005353155489823487194261007156268221600957231776941920737602248964738959524585253395570825222539 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (210645897986731581783337617040086263188520005353155489823487194261007156268221600957231776941920737602248964738959524585253395570825222539 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G006082F01AtanDown) * q11EdgeS005G006082F01AtanP6) / (13 : Rat)) = N3.frac (210645897986731581783337617040086263188520005353155489823487194261007156268221600957231776941920737602248964738959524585253395570825222539) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-319235927507188239203158445888484582709894168685634389491267046437562273148249804538438536955425953433096155535314756351864207578703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (210645897986731581783337617040086263188520005353155489823487194261007156268221600957231776941920737602248964738959524585253395570825222539 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1254280804764208356548023921486687482768548127630123374156110976506519960224040831323747257828893845726341884010060566740569689385386614508315579389761649251 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanH0) - (((-q11EdgeS005G006082F01AtanDown) * q11EdgeS005G006082F01AtanP6) / (13 : Rat))) = N3.frac (-1254280804764208356548023921486687482768548127630123374156110976506519960224040831323747257828893845726341884010060566740569689385386614508315579389761649251) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-319235927507188239203158445888484582709894168685634389491267046437562273148249804538438536955425953433096155535314756351864207578703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (210645897986731581783337617040086263188520005353155489823487194261007156268221600957231776941920737602248964738959524585253395570825222539 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1254280804764206896771950873436825724238862039832319477712473879138975483457784602544154319053199212110127676499348983155244048395881238702284273570969453981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanH0) + (((-q11EdgeS005G006082F01AtanDown) * q11EdgeS005G006082F01AtanP6) / (13 : Rat))) = N3.frac (-1254280804764206896771950873436825724238862039832319477712473879138975483457784602544154319053199212110127676499348983155244048395881238702284273570969453981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-73177947957 : Int) * 549755813888 - (-36588973979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G006082F01AtanUp - q11EdgeS005G006082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1254280804764206896771950873436825724238862039832319477712473879138975483457784602544154319053199212110127676499348983155244048395881238702284273570969453981 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1254280804747041471546244834610826695037686114998036567148955370167973197661114086189767558511412201805868033452364802965746518936857135422929593296113272221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanH0) + (((-q11EdgeS005G006082F01AtanDown) * q11EdgeS005G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F01AtanUp - q11EdgeS005G006082F01AtanDown)) = N3.frac (-1254280804747041471546244834610826695037686114998036567148955370167973197661114086189767558511412201805868033452364802965746518936857135422929593296113272221) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G006082F01AtanSeries.lo = N3.frac (-1254280804764208356548023921486687482768548127630123374156110976506519960224040831323747257828893845726341884010060566740569689385386614508315579389761649251) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96569a246a56207b
  have hBridge53 : q11EdgeS005G006082F01AtanSeries.hi = N3.frac (-1254280804747041471546244834610826695037686114998036567148955370167973197661114086189767558511412201805868033452364802965746518936857135422929593296113272221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99b954a276a305f2
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1254280804764208356548023921486687482768548127630123374156110976506519960224040831323747257828893845726341884010060566740569689385386614508315579389761649251 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1254280804764208356548023921486687482768548127630123374156110976506519960224040831323747257828893845726341884010060566740569689385386614508315579389761649251 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanH0) - (((-q11EdgeS005G006082F01AtanDown) * q11EdgeS005G006082F01AtanP6) / (13 : Rat))) = q11EdgeS005G006082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1254280804747041471546244834610826695037686114998036567148955370167973197661114086189767558511412201805868033452364802965746518936857135422929593296113272221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1254280804747041471546244834610826695037686114998036567148955370167973197661114086189767558511412201805868033452364802965746518936857135422929593296113272221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G006082F01AtanDown * q11EdgeS005G006082F01AtanH0) + (((-q11EdgeS005G006082F01AtanDown) * q11EdgeS005G006082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F01AtanUp - q11EdgeS005G006082F01AtanDown)) = q11EdgeS005G006082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_71c617bff1311f5f : q11EdgeS005G006082F01AtanShifted.lo = N3.frac (714913519177532226573472635750747816722054034625394348218969655015813825141082987383516692664269854328010356289658716267335324524497815468443495030859497412332035145912589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f990fca158c983c8 : q11EdgeS005G006082F01AtanShifted.hi = N3.frac (142982703835833877661432439738407239405646411426010943334113759654246520975397115191632798366293604431162175893651514999682073962066707866035349903822625442126959235054743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanShifted_exact : atanS q11EdgeS005G006082F01AtanReduced = q11EdgeS005G006082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082F01AtanReduced q11EdgeS005G006082F01AtanRatio q11EdgeS005G006082F01AtanIndex q11EdgeS005G006082F01AtanSeries q11EdgeS005G006082F01AtanShifted
    q11EdgeS005G006082F01AtanIndex_exact q11EdgeS005G006082F01AtanRatio_exact q11EdgeS005G006082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F01AtanSeries.lo = N3.frac (-1254280804764208356548023921486687482768548127630123374156110976506519960224040831323747257828893845726341884010060566740569689385386614508315579389761649251) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96569a246a56207b
  have hBridge9 : q11EdgeS005G006082F01AtanSeries.hi = N3.frac (-1254280804747041471546244834610826695037686114998036567148955370167973197661114086189767558511412201805868033452364802965746518936857135422929593296113272221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99b954a276a305f2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1254280804764208356548023921486687482768548127630123374156110976506519960224040831323747257828893845726341884010060566740569689385386614508315579389761649251 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (714913519177532226573472635750747816722054034625394348218969655015813825141082987383516692664269854328010356289658716267335324524497815468443495030859497412332035145912589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G006082F01AtanSeries.lo) = N3.frac (714913519177532226573472635750747816722054034625394348218969655015813825141082987383516692664269854328010356289658716267335324524497815468443495030859497412332035145912589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1254280804747041471546244834610826695037686114998036567148955370167973197661114086189767558511412201805868033452364802965746518936857135422929593296113272221 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (142982703835833877661432439738407239405646411426010943334113759654246520975397115191632798366293604431162175893651514999682073962066707866035349903822625442126959235054743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G006082F01AtanSeries.hi) = N3.frac (142982703835833877661432439738407239405646411426010943334113759654246520975397115191632798366293604431162175893651514999682073962066707866035349903822625442126959235054743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082F01AtanShifted.lo = N3.frac (714913519177532226573472635750747816722054034625394348218969655015813825141082987383516692664269854328010356289658716267335324524497815468443495030859497412332035145912589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71c617bff1311f5f
  have hBridge21 : q11EdgeS005G006082F01AtanShifted.hi = N3.frac (142982703835833877661432439738407239405646411426010943334113759654246520975397115191632798366293604431162175893651514999682073962066707866035349903822625442126959235054743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f990fca158c983c8
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (714913519177532226573472635750747816722054034625394348218969655015813825141082987383516692664269854328010356289658716267335324524497815468443495030859497412332035145912589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (714913519177532226573472635750747816722054034625394348218969655015813825141082987383516692664269854328010356289658716267335324524497815468443495030859497412332035145912589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G006082F01AtanSeries.lo) = q11EdgeS005G006082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (142982703835833877661432439738407239405646411426010943334113759654246520975397115191632798366293604431162175893651514999682073962066707866035349903822625442126959235054743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (142982703835833877661432439738407239405646411426010943334113759654246520975397115191632798366293604431162175893651514999682073962066707866035349903822625442126959235054743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G006082F01AtanSeries.hi) = q11EdgeS005G006082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_74f28f5cd1714528 : q11EdgeS005G006082F01AtanPositive.lo = N3.frac (422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7dc3b8782c0d12c5 : q11EdgeS005G006082F01AtanPositive.hi = N3.frac (2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F01AtanPositive_exact : atanP q11EdgeS005G006082F01AtanMagnitude = q11EdgeS005G006082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082F01AtanMagnitude q11EdgeS005G006082F01AtanReduced q11EdgeS005G006082F01AtanShifted q11EdgeS005G006082F01AtanPositive
    q11EdgeS005G006082F01AtanReduced_exact q11EdgeS005G006082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F01AtanMagnitude = N3.frac (25356067752679413355021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 10636505815850000000000 < (25356067752679413355021 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G006082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G006082F01AtanShifted.lo = N3.frac (714913519177532226573472635750747816722054034625394348218969655015813825141082987383516692664269854328010356289658716267335324524497815468443495030859497412332035145912589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71c617bff1311f5f
  have hBridge24 : q11EdgeS005G006082F01AtanShifted.hi = N3.frac (142982703835833877661432439738407239405646411426010943334113759654246520975397115191632798366293604431162175893651514999682073962066707866035349903822625442126959235054743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f990fca158c983c8
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (142982703835833877661432439738407239405646411426010943334113759654246520975397115191632798366293604431162175893651514999682073962066707866035349903822625442126959235054743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F01AtanShifted.hi) = N3.frac (422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (714913519177532226573472635750747816722054034625394348218969655015813825141082987383516692664269854328010356289658716267335324524497815468443495030859497412332035145912589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F01AtanShifted.lo) = N3.frac (2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G006082F01AtanPositive.lo = N3.frac (422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74f28f5cd1714528
  have hBridge46 : q11EdgeS005G006082F01AtanPositive.hi = N3.frac (2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7dc3b8782c0d12c5
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F01AtanShifted.hi) = q11EdgeS005G006082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F01AtanShifted.lo) = q11EdgeS005G006082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G006082F01AtanValue_exact : atanI q11EdgeS005G006082F01AtanArgument = q11EdgeS005G006082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082F01AtanArgument q11EdgeS005G006082F01AtanMagnitude q11EdgeS005G006082F01AtanPositive q11EdgeS005G006082F01AtanValue
    q11EdgeS005G006082F01AtanMagnitude_exact q11EdgeS005G006082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F01AtanArgument = N3.frac (25356067752679413355021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (25356067752679413355021 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F01AtanPositive.lo = N3.frac (422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74f28f5cd1714528
  have hBridge10 : q11EdgeS005G006082F01AtanPositive.hi = N3.frac (2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7dc3b8782c0d12c5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1290393074352 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64590703218952365678373602626965855378192631050719629051246292428983164571013634102509578745676680923697496529815965628693967276457153665910580518055353553964986875772928 rfl
  have hInt13 : (422480503646111848167985739652837840109232319382873982395568426055534171265440327499006995278723176610993020053561695313067662743493157744489644529249028467626090563093353 : Int) * 1099511627776 < ((1290393074352 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295394355210446341681841558246079075802468113490320052204307564201608502565335402334787543590310508428992177997835263371819195128595110811841332385419846446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS005G006082F01AtanPositive.lo) = N3.frac (1290393074352) 1099511627776 := root129_rdn_cert (1290393074352 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1290393074354 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 323106596584551798647451625413454502151425133902945229029542568291371448064203947010886315329777132215734894077490554875192132111628963412911268202464816577758799956279295 rfl
  have hInt17 : (2112402518232196402582617887666212548536344998440856403708957792146615628094493072485447067239222776793698051504807015030230600866492793309194306194625078748377011667414771 : Int) * 1099511627776 ≤ (1290393074354 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1476818695562441738153624178951770153751878588802253177248226714861586887617541235175599296350158814547713478560765590127373679913632358975848296314911183422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS005G006082F01AtanPositive.hi) = N3.frac (1290393074354) 1099511627776 := root129_rup_cert (1290393074354 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082F01AtanValue.lo = N3.frac (80649567147) (68719476736) := by simp only [q11EdgeS005G006082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082F01AtanValue.hi = N3.frac (645196537177) (549755813888) := by simp only [q11EdgeS005G006082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1290393074352 : Int) * 68719476736 = (80649567147 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082F01AtanPositive.lo) = q11EdgeS005G006082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1290393074354 : Int) * 549755813888 = (645196537177 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082F01AtanPositive.hi) = q11EdgeS005G006082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082F01 : EV := ⟨⟨((215038915115 : Rat) / 137438953472), ((860155660463 : Rat) / 549755813888)⟩, ⟨((595090517559 : Rat) / 549755813888), ((1190181035119 : Rat) / 1099511627776)⟩, ⟨((80649567147 : Rat) / 68719476736), ((645196537177 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G006082F01AtU_exact : edge q11EdgeS005G006082F01U q11EdgeS005G006082Y = q11EdgeS005G006082F01 := by
  refine q11Edge082_exact q11EdgeS005G006082F01U q11EdgeS005G006082Y q11EdgeS005G006082F01LogArgument q11EdgeS005G006082F01AtanArgument q11EdgeS005G006082F01LogValue q11EdgeS005G006082F01AtanValue q11EdgeS005G006082F01
    q11EdgeS005G006082F01LogArgument_exact q11EdgeS005G006082F01AtanArgument_exact q11EdgeS005G006082F01LogValue_exact q11EdgeS005G006082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F01U = N3.frac (25356067752679413355021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (25356067752679413355021 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082F01LogValue.lo = N3.frac (595090517559) (274877906944) := by simp only [q11EdgeS005G006082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082F01LogValue.hi = N3.frac (1190181035119) (549755813888) := by simp only [q11EdgeS005G006082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (595090517559 : Int) * (549755813888 : Int) = (595090517559 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.lo) = N3.frac (595090517559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1190181035119 : Int) * (1099511627776 : Int) = (1190181035119 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.hi) = N3.frac (1190181035119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082F01AtanValue.lo = N3.frac (80649567147) (68719476736) := by simp only [q11EdgeS005G006082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082F01AtanValue.hi = N3.frac (645196537177) (549755813888) := by simp only [q11EdgeS005G006082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((595090517559 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (45334703671 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.lo) - (1 : Rat)) = N3.frac (45334703671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (25356067752679413355021 : Int) * (45334703671 : Int) * (5120845381125528212870015221760000 : Int) = (1149509817829520120711996954982091 : Int) * 9314763485464078645000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.lo) - (1 : Rat))) = N3.frac (1149509817829520120711996954982091) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1000165113501079729076174848 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (80649567147 : Int) * (1000165113501079729076174848 : Int) = (1340358734382579049812421875 : Int) * 1862952697092815729 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082F01AtanValue.lo) = N3.frac (1340358734382579049812421875) (1000165113501079729076174848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1000165113501079729076174848 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1149509817829520120711996954982091 : Int) * 1000165113501079729076174848 + (1340358734382579049812421875 : Int) * 5120845381125528212870015221760000) * (5120845381125528212870015221760000 : Int) = (8012146537868324855751596954982091 : Int) * 5120845381125528212870015221760000 * 1000165113501079729076174848 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F01AtanValue.lo)) = N3.frac (8012146537868324855751596954982091) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1190181035119 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (90669407343 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.hi) - (1 : Rat)) = N3.frac (90669407343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (25356067752679413355021 : Int) * (90669407343 : Int) * (10241690762251056425740030443520000 : Int) = (2299019635684396309176673323319203 : Int) * 9314763485464078645000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.hi) - (1 : Rat))) = N3.frac (2299019635684396309176673323319203) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (645196537177 : Int) * (8001320908008637832609398784 : Int) = (10722869875077251938836640625 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082F01AtanValue.hi) = N3.frac (10722869875077251938836640625) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2299019635684396309176673323319203 : Int) * 8001320908008637832609398784 + (10722869875077251938836640625 : Int) * 10241690762251056425740030443520000) * (10241690762251056425740030443520000 : Int) = (16024293075783278790887573323319203 : Int) * 10241690762251056425740030443520000 * 8001320908008637832609398784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F01AtanValue.hi)) = N3.frac (16024293075783278790887573323319203) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5120845381125528212870015221760000 : Nat) := by decide +kernel
  have hInt79 : (1720311320920 : Int) * 5120845381125528212870015221760000 ≤ (8012146537868324855751596954982091 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8012146537868324855751596954982091 : Int) * 1099511627776 < ((1720311320920 : Int)+1) * 5120845381125528212870015221760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F01AtanValue.lo))) = N3.frac (1720311320920) 1099511627776 := root129_rdn_cert (1720311320920 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10241690762251056425740030443520000 : Nat) := by decide +kernel
  have hInt83 : ((1720311320926 : Int)-1) * 10241690762251056425740030443520000 < (16024293075783278790887573323319203 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (16024293075783278790887573323319203 : Int) * 1099511627776 ≤ (1720311320926 : Int) * 10241690762251056425740030443520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F01AtanValue.hi))) = N3.frac (1720311320926) 1099511627776 := root129_rup_cert (1720311320926 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082F01.g.lo = N3.frac (215038915115) (137438953472) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1720311320920 : Int) * 137438953472 = (215038915115 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F01AtanValue.lo))) = q11EdgeS005G006082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082F01.g.hi = N3.frac (860155660463) (549755813888) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1720311320926 : Int) * 549755813888 = (860155660463 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F01AtanValue.hi))) = q11EdgeS005G006082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082F01.l.lo = N3.frac (595090517559) (549755813888) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (595090517559 : Int) * 549755813888 = (595090517559 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.lo) = q11EdgeS005G006082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082F01.l.hi = N3.frac (1190181035119) (1099511627776) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1190181035119 : Int) * 1099511627776 = (1190181035119 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F01LogValue.hi) = q11EdgeS005G006082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082F01.a.lo = N3.frac (80649567147) (68719476736) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (80649567147 : Int) * 68719476736 = (80649567147 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082F01AtanValue.lo = q11EdgeS005G006082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082F01.a.hi = N3.frac (645196537177) (549755813888) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (645196537177 : Int) * 549755813888 = (645196537177 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082F01AtanValue.hi = q11EdgeS005G006082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082F01_exact : edge (q11EdgeS005G006082X + frequencyEdge 1) q11EdgeS005G006082Y = q11EdgeS005G006082F01 := by
  rw [q11EdgeS005G006082F01U_exact]
  exact q11EdgeS005G006082F01AtU_exact

end Li2Lean.P0.Q11Data
end
