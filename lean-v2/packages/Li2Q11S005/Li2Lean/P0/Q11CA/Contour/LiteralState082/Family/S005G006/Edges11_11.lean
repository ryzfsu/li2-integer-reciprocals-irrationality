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

def q11EdgeS005G006082F02U : Rat := ((34670831238143492000021 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082F02LogArgument : Rat := ((1315201794714437460588705456866066026664000441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082F02AtanArgument : Rat := ((34670831238143492000021 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082F02U_exact : q11EdgeS005G006082X + frequencyEdge 2 = q11EdgeS005G006082F02U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 2 + (5 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (34670831238143492000021 : Int) * 9314763485464078645000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X + frequencyEdge 2) = N3.frac (34670831238143492000021) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082F02U = N3.frac (34670831238143492000021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34670831238143492000021 : Int) * 9314763485464078645000 = (34670831238143492000021 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X + frequencyEdge 2) = q11EdgeS005G006082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082F02LogArgument_exact : q11EdgeS005G006082F02U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082F02LogArgument := by
  have hBridge1 : q11EdgeS005G006082F02U = N3.frac (34670831238143492000021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34670831238143492000021 : Int) * (34670831238143492000021 : Int) * (86764818790134910858443924638745036025000000 : Int) = (1202066538743826586477482956866066026664000441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F02U * q11EdgeS005G006082F02U) = N3.frac (1202066538743826586477482956866066026664000441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02U ^ 2) = (q11EdgeS005G006082F02U * q11EdgeS005G006082F02U) := pow_two q11EdgeS005G006082F02U
  have hBridge8 : (q11EdgeS005G006082F02U ^ 2) = N3.frac (1202066538743826586477482956866066026664000441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1202066538743826586477482956866066026664000441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (1315201794714437460588705456866066026664000441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082F02U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (1315201794714437460588705456866066026664000441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082F02LogArgument = N3.frac (1315201794714437460588705456866066026664000441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1315201794714437460588705456866066026664000441 : Int) * 86764818790134910858443924638745036025000000 = (1315201794714437460588705456866066026664000441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082F02U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082F02AtanArgument_exact : q11EdgeS005G006082F02U / q11EdgeS005G006082Y = q11EdgeS005G006082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G006082F02U = N3.frac (34670831238143492000021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34670831238143492000021 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (34670831238143492000021 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F02U / q11EdgeS005G006082Y) = N3.frac (34670831238143492000021) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082F02AtanArgument = N3.frac (34670831238143492000021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34670831238143492000021 : Int) * 10636505815850000000000 = (34670831238143492000021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F02U / q11EdgeS005G006082Y) = q11EdgeS005G006082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082F02LogK : Int := 4
def q11EdgeS005G006082F02LogDown : Rat := ((1041666200601 : Rat) / 1099511627776)
def q11EdgeS005G006082F02LogUp : Rat := ((520833100301 : Rat) / 549755813888)
def q11EdgeS005G006082F02LogY : Rat := ((-57845427175 : Rat) / 2141177828377)
theorem q11EdgeS005G006082F02LogK_exact : logRed q11EdgeS005G006082F02LogArgument = q11EdgeS005G006082F02LogK := by
  have hBridge1 : q11EdgeS005G006082F02LogArgument = N3.frac (1315201794714437460588705456866066026664000441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1715839909917268159408787618851208745569161 : Int) * 1315201794714437460588705456866066026664000441 + (-26009110148944746865113632761161060672211108 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082F02LogArgument.num = (1315201794714437460588705456866066026664000441 : Int) ∧ q11EdgeS005G006082F02LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (1715839909917268159408787618851208745569161) (-26009110148944746865113632761161060672211108) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1315201794714437460588705456866066026664000441 := by decide +kernel
  have hInt6 : (1315201794714437460588705456866066026664000441 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1315201794714437460588705456866066026664000441 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1315201794714437460588705456866066026664000441 : Int) * 1 * (1388237100642158573735102794219920576400000000 : Int) = (1315201794714437460588705456866066026664000441 : Int) * 86764818790134910858443924638745036025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F02LogArgument / pow2z (4 : Int)) = N3.frac (1315201794714437460588705456866066026664000441) (1388237100642158573735102794219920576400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1315201794714437460588705456866066026664000441 : Int) * 3 ≤ (4 : Int) * 1388237100642158573735102794219920576400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1388237100642158573735102794219920576400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1388237100642158573735102794219920576400000000 ≤ (1315201794714437460588705456866066026664000441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 145 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1315201794714437460588705456866066026664000441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G006082F02LogDown_exact : rdn (q11EdgeS005G006082F02LogArgument / pow2z q11EdgeS005G006082F02LogK) = q11EdgeS005G006082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F02LogArgument = N3.frac (1315201794714437460588705456866066026664000441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1388237100642158573735102794219920576400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1315201794714437460588705456866066026664000441 : Int) * 1 * (1388237100642158573735102794219920576400000000 : Int) = (1315201794714437460588705456866066026664000441 : Int) * 86764818790134910858443924638745036025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F02LogArgument / pow2z q11EdgeS005G006082F02LogK) = N3.frac (1315201794714437460588705456866066026664000441) (1388237100642158573735102794219920576400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1388237100642158573735102794219920576400000000 : Nat) := by decide +kernel
  have hInt17 : (1041666200601 : Int) * 1388237100642158573735102794219920576400000000 ≤ (1315201794714437460588705456866066026664000441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1315201794714437460588705456866066026664000441 : Int) * 1099511627776 < ((1041666200601 : Int)+1) * 1388237100642158573735102794219920576400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082F02LogArgument / pow2z q11EdgeS005G006082F02LogK)) = N3.frac (1041666200601) 1099511627776 := root129_rdn_cert (1041666200601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F02LogDown = N3.frac (1041666200601) (1099511627776) := by simp only [q11EdgeS005G006082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1041666200601 : Int) * 1099511627776 = (1041666200601 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082F02LogArgument / pow2z q11EdgeS005G006082F02LogK)) = q11EdgeS005G006082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F02LogUp_exact : rup (q11EdgeS005G006082F02LogArgument / pow2z q11EdgeS005G006082F02LogK) = q11EdgeS005G006082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G006082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F02LogArgument = N3.frac (1315201794714437460588705456866066026664000441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1388237100642158573735102794219920576400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1315201794714437460588705456866066026664000441 : Int) * 1 * (1388237100642158573735102794219920576400000000 : Int) = (1315201794714437460588705456866066026664000441 : Int) * 86764818790134910858443924638745036025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F02LogArgument / pow2z q11EdgeS005G006082F02LogK) = N3.frac (1315201794714437460588705456866066026664000441) (1388237100642158573735102794219920576400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1388237100642158573735102794219920576400000000 : Nat) := by decide +kernel
  have hInt17 : ((1041666200602 : Int)-1) * 1388237100642158573735102794219920576400000000 < (1315201794714437460588705456866066026664000441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1315201794714437460588705456866066026664000441 : Int) * 1099511627776 ≤ (1041666200602 : Int) * 1388237100642158573735102794219920576400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082F02LogArgument / pow2z q11EdgeS005G006082F02LogK)) = N3.frac (1041666200602) 1099511627776 := root129_rup_cert (1041666200602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082F02LogUp = N3.frac (520833100301) (549755813888) := by simp only [q11EdgeS005G006082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1041666200602 : Int) * 549755813888 = (520833100301 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082F02LogArgument / pow2z q11EdgeS005G006082F02LogK)) = q11EdgeS005G006082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082F02LogY_exact : logCoordinate q11EdgeS005G006082F02LogDown = q11EdgeS005G006082F02LogY := by
  have hBridge1 : q11EdgeS005G006082F02LogDown = N3.frac (1041666200601) (1099511627776) := by simp only [q11EdgeS005G006082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1041666200601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-57845427175 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082F02LogDown - (1 : Rat)) = N3.frac (-57845427175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1041666200601 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2141177828377 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082F02LogDown + (1 : Rat)) = N3.frac (2141177828377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-57845427175 : Int) * 1099511627776 * (2141177828377 : Int) = (-57845427175 : Int) * 1099511627776 * (2141177828377 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082F02LogDown - (1 : Rat)) / (q11EdgeS005G006082F02LogDown + (1 : Rat))) = N3.frac (-57845427175) (2141177828377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082F02LogDown = ((q11EdgeS005G006082F02LogDown - (1 : Rat)) / (q11EdgeS005G006082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082F02LogDown = N3.frac (-57845427175) (2141177828377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-57845427175 : Int) * 2141177828377 = (-57845427175 : Int) * 2141177828377 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082F02LogDown = q11EdgeS005G006082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082F02LogH0 : Rat := ((200571056019043722863327987291005808955597495756068475873946423787777143873394324197454099227335735882596578961892688560203876 : Rat) / 200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251)
def q11EdgeS005G006082F02LogH1 : Rat := ((14585659816216305659118177142122087184270611653182578568786345009867780245833837442884632176776995073 : Rat) / 43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219)
def q11EdgeS005G006082F02LogH2 : Rat := ((9545047559044715460843773370624173414786159413229337039083264067477744658336 : Rat) / 47700356511257113630383713465694491003950555504385020559203747438772208401055)
def q11EdgeS005G006082F02LogH3 : Rat := ((297436809521387308388740345129664521982626216446137 : Rat) / 2080875731831355545810318110415396884033290053715459)
def q11EdgeS005G006082F02LogH4 : Rat := ((50461182261071226387321044 : Rat) / 453879606780591320978958771)
def q11EdgeS005G006082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F02LogP1 : Rat := ((3346093445058228480625 : Rat) / 4584642492733245666454129)
def q11EdgeS005G006082F02LogP2 : Rat := ((11196341343061643899666634562205896000390625 : Rat) / 21018946786175308543538566771872695798316061148641)
def q11EdgeS005G006082F02LogP3 : Rat := ((37464004376653008828564115003799981421823149124472635500244140625 : Rat) / 96364356588398209354310532253928264654445566675525294058997469573277188689)
def q11EdgeS005G006082F02LogP4 : Rat := ((125358059470351415933766368903363267443753258254251363920212055414539356250152587890625 : Rat) / 441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881)
def q11EdgeS005G006082F02LogP5 : Rat := ((419459781078962454039501156333636298942290774157627912071269358500474789357752285839318672070407867431640625 : Rat) / 2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649)
def q11EdgeS005G006082F02LogP6 : Rat := ((1403551623933875800598211697128042198971097829961572039666864460881794833518331758906129367050440572849294154052793979644775390625 : Rat) / 9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721)
theorem q11EdgeS005G006082F02LogH6_exact : hsum (q11EdgeS005G006082F02LogY ^ 2) 6 0 = q11EdgeS005G006082F02LogH6 := by
  have hBridge1 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge8 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082F02LogH5_exact : hsum (q11EdgeS005G006082F02LogY ^ 2) 5 1 = q11EdgeS005G006082F02LogH5 := by
  have hBridge1 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge8 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3346093445058228480625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4584642492733245666454129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH6)) = q11EdgeS005G006082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 5 0 q11EdgeS005G006082F02LogH6 q11EdgeS005G006082F02LogH5 q11EdgeS005G006082F02LogH6_exact hBridge32
theorem q11EdgeS005G006082F02LogH4_exact : hsum (q11EdgeS005G006082F02LogY ^ 2) 4 2 = q11EdgeS005G006082F02LogH4 := by
  have hBridge1 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge8 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F02LogH4 = N3.frac (50461182261071226387321044) (453879606780591320978958771) := by simp only [q11EdgeS005G006082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50431067420065702330995419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3346093445058228480625 : Int) * (1 : Int) * (50431067420065702330995419 : Int) = (3346093445058228480625 : Int) * 4584642492733245666454129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH5) = N3.frac (3346093445058228480625) (50431067420065702330995419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50431067420065702330995419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (453879606780591320978958771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50431067420065702330995419 + (3346093445058228480625 : Int) * 9) * (453879606780591320978958771 : Int) = (50461182261071226387321044 : Int) * 9 * 50431067420065702330995419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH5)) = N3.frac (50461182261071226387321044) (453879606780591320978958771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453879606780591320978958771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (453879606780591320978958771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50461182261071226387321044 : Int) * 453879606780591320978958771 = (50461182261071226387321044 : Int) * 453879606780591320978958771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH5)) = q11EdgeS005G006082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 4 1 q11EdgeS005G006082F02LogH5 q11EdgeS005G006082F02LogH4 q11EdgeS005G006082F02LogH5_exact hBridge32
theorem q11EdgeS005G006082F02LogH3_exact : hsum (q11EdgeS005G006082F02LogY ^ 2) 3 3 = q11EdgeS005G006082F02LogH3 := by
  have hBridge1 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge8 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F02LogH3 = N3.frac (297436809521387308388740345129664521982626216446137) (2080875731831355545810318110415396884033290053715459) := by simp only [q11EdgeS005G006082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F02LogH4 = N3.frac (50461182261071226387321044) (453879606780591320978958771) := by simp only [q11EdgeS005G006082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (453879606780591320978958771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2080875731831355545810318110415396884033290053715459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3346093445058228480625 : Int) * (50461182261071226387321044 : Int) * (2080875731831355545810318110415396884033290053715459 : Int) = (168847831193658987266329356036395692156208772500 : Int) * 4584642492733245666454129 * 453879606780591320978958771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH4) = N3.frac (168847831193658987266329356036395692156208772500) (2080875731831355545810318110415396884033290053715459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2080875731831355545810318110415396884033290053715459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2080875731831355545810318110415396884033290053715459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2080875731831355545810318110415396884033290053715459 + (168847831193658987266329356036395692156208772500 : Int) * 7) * (2080875731831355545810318110415396884033290053715459 : Int) = (297436809521387308388740345129664521982626216446137 : Int) * 7 * 2080875731831355545810318110415396884033290053715459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH4)) = N3.frac (297436809521387308388740345129664521982626216446137) (2080875731831355545810318110415396884033290053715459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2080875731831355545810318110415396884033290053715459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2080875731831355545810318110415396884033290053715459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (297436809521387308388740345129664521982626216446137 : Int) * 2080875731831355545810318110415396884033290053715459 = (297436809521387308388740345129664521982626216446137 : Int) * 2080875731831355545810318110415396884033290053715459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH4)) = q11EdgeS005G006082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 3 2 q11EdgeS005G006082F02LogH4 q11EdgeS005G006082F02LogH3 q11EdgeS005G006082F02LogH4_exact hBridge32
theorem q11EdgeS005G006082F02LogH2_exact : hsum (q11EdgeS005G006082F02LogY ^ 2) 2 4 = q11EdgeS005G006082F02LogH2 := by
  have hBridge1 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge8 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F02LogH2 = N3.frac (9545047559044715460843773370624173414786159413229337039083264067477744658336) (47700356511257113630383713465694491003950555504385020559203747438772208401055) := by simp only [q11EdgeS005G006082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F02LogH3 = N3.frac (297436809521387308388740345129664521982626216446137) (2080875731831355545810318110415396884033290053715459) := by simp only [q11EdgeS005G006082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2080875731831355545810318110415396884033290053715459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9540071302251422726076742693138898200790111100877004111840749487754441680211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3346093445058228480625 : Int) * (297436809521387308388740345129664521982626216446137 : Int) * (9540071302251422726076742693138898200790111100877004111840749487754441680211 : Int) = (995251358658546953406135497055042799209662470466585448502915944660595625 : Int) * 4584642492733245666454129 * 2080875731831355545810318110415396884033290053715459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH3) = N3.frac (995251358658546953406135497055042799209662470466585448502915944660595625) (9540071302251422726076742693138898200790111100877004111840749487754441680211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9540071302251422726076742693138898200790111100877004111840749487754441680211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47700356511257113630383713465694491003950555504385020559203747438772208401055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9540071302251422726076742693138898200790111100877004111840749487754441680211 + (995251358658546953406135497055042799209662470466585448502915944660595625 : Int) * 5) * (47700356511257113630383713465694491003950555504385020559203747438772208401055 : Int) = (9545047559044715460843773370624173414786159413229337039083264067477744658336 : Int) * 5 * 9540071302251422726076742693138898200790111100877004111840749487754441680211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH3)) = N3.frac (9545047559044715460843773370624173414786159413229337039083264067477744658336) (47700356511257113630383713465694491003950555504385020559203747438772208401055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47700356511257113630383713465694491003950555504385020559203747438772208401055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47700356511257113630383713465694491003950555504385020559203747438772208401055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9545047559044715460843773370624173414786159413229337039083264067477744658336 : Int) * 47700356511257113630383713465694491003950555504385020559203747438772208401055 = (9545047559044715460843773370624173414786159413229337039083264067477744658336 : Int) * 47700356511257113630383713465694491003950555504385020559203747438772208401055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH3)) = q11EdgeS005G006082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 2 3 q11EdgeS005G006082F02LogH3 q11EdgeS005G006082F02LogH2 q11EdgeS005G006082F02LogH3_exact hBridge32
theorem q11EdgeS005G006082F02LogH1_exact : hsum (q11EdgeS005G006082F02LogY ^ 2) 1 5 = q11EdgeS005G006082F02LogH1 := by
  have hBridge1 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge8 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F02LogH1 = N3.frac (14585659816216305659118177142122087184270611653182578568786345009867780245833837442884632176776995073) (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219) := by simp only [q11EdgeS005G006082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F02LogH2 = N3.frac (9545047559044715460843773370624173414786159413229337039083264067477744658336) (47700356511257113630383713465694491003950555504385020559203747438772208401055) := by simp only [q11EdgeS005G006082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47700356511257113630383713465694491003950555504385020559203747438772208401055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3346093445058228480625 : Int) * (9545047559044715460843773370624173414786159413229337039083264067477744658336 : Int) * (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 : Int) = (6387724214017713296455208600446296365124502943034249384016720905170634758831348150995323004148000 : Int) * 4584642492733245666454129 * 47700356511257113630383713465694491003950555504385020559203747438772208401055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH2) = N3.frac (6387724214017713296455208600446296365124502943034249384016720905170634758831348150995323004148000) (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 + (6387724214017713296455208600446296365124502943034249384016720905170634758831348150995323004148000 : Int) * 3) * (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 : Int) = (14585659816216305659118177142122087184270611653182578568786345009867780245833837442884632176776995073 : Int) * 3 * 43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH2)) = N3.frac (14585659816216305659118177142122087184270611653182578568786345009867780245833837442884632176776995073) (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14585659816216305659118177142122087184270611653182578568786345009867780245833837442884632176776995073 : Int) * 43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 = (14585659816216305659118177142122087184270611653182578568786345009867780245833837442884632176776995073 : Int) * 43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH2)) = q11EdgeS005G006082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 1 4 q11EdgeS005G006082F02LogH2 q11EdgeS005G006082F02LogH1 q11EdgeS005G006082F02LogH2_exact hBridge32
theorem q11EdgeS005G006082F02LogH0_exact : hsum (q11EdgeS005G006082F02LogY ^ 2) 0 6 = q11EdgeS005G006082F02LogH0 := by
  have hBridge1 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge8 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082F02LogH0 = N3.frac (200571056019043722863327987291005808955597495756068475873946423787777143873394324197454099227335735882596578961892688560203876) (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251) := by simp only [q11EdgeS005G006082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082F02LogH1 = N3.frac (14585659816216305659118177142122087184270611653182578568786345009867780245833837442884632176776995073) (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219) := by simp only [q11EdgeS005G006082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3346093445058228480625 : Int) * (14585659816216305659118177142122087184270611653182578568786345009867780245833837442884632176776995073 : Int) * (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 : Int) = (48804980702890585878103129230484589949311774583848701652617711638807155717456743502688122958461991789378307317553900960625 : Int) * 4584642492733245666454129 * 43737816276006863837465165800564922663716461450718632958206984866887828833225018284200910561318541219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH1) = N3.frac (48804980702890585878103129230484589949311774583848701652617711638807155717456743502688122958461991789378307317553900960625) (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 + (48804980702890585878103129230484589949311774583848701652617711638807155717456743502688122958461991789378307317553900960625 : Int) * 1) * (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 : Int) = (200571056019043722863327987291005808955597495756068475873946423787777143873394324197454099227335735882596578961892688560203876 : Int) * 1 * 200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH1)) = N3.frac (200571056019043722863327987291005808955597495756068475873946423787777143873394324197454099227335735882596578961892688560203876) (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (200571056019043722863327987291005808955597495756068475873946423787777143873394324197454099227335735882596578961892688560203876 : Int) * 200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 = (200571056019043722863327987291005808955597495756068475873946423787777143873394324197454099227335735882596578961892688560203876 : Int) * 200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082F02LogY ^ 2) * q11EdgeS005G006082F02LogH1)) = q11EdgeS005G006082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 0 5 q11EdgeS005G006082F02LogH1 q11EdgeS005G006082F02LogH0 q11EdgeS005G006082F02LogH1_exact hBridge32
theorem q11EdgeS005G006082F02LogP0_exact : (q11EdgeS005G006082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F02LogP0 := by
  have hBridge1 : q11EdgeS005G006082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082F02LogP1_exact : (q11EdgeS005G006082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F02LogP1 := by
  have hBridge1 : q11EdgeS005G006082F02LogP1 = N3.frac (3346093445058228480625) (4584642492733245666454129) := by simp only [q11EdgeS005G006082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge10 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3346093445058228480625 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 1 * 4584642492733245666454129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F02LogP0 * (q11EdgeS005G006082F02LogY ^ 2)) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3346093445058228480625 : Int) * 4584642492733245666454129 = (3346093445058228480625 : Int) * 4584642492733245666454129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F02LogP0 * (q11EdgeS005G006082F02LogY ^ 2)) = q11EdgeS005G006082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 0 q11EdgeS005G006082F02LogP0 q11EdgeS005G006082F02LogP1 q11EdgeS005G006082F02LogP0_exact hBridge19
theorem q11EdgeS005G006082F02LogP2_exact : (q11EdgeS005G006082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F02LogP2 := by
  have hBridge1 : q11EdgeS005G006082F02LogP2 = N3.frac (11196341343061643899666634562205896000390625) (21018946786175308543538566771872695798316061148641) := by simp only [q11EdgeS005G006082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F02LogP1 = N3.frac (3346093445058228480625) (4584642492733245666454129) := by simp only [q11EdgeS005G006082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge10 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge9.trans hBridge8
  have hInt11 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21018946786175308543538566771872695798316061148641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3346093445058228480625 : Int) * (3346093445058228480625 : Int) * (21018946786175308543538566771872695798316061148641 : Int) = (11196341343061643899666634562205896000390625 : Int) * 4584642492733245666454129 * 4584642492733245666454129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F02LogP1 * (q11EdgeS005G006082F02LogY ^ 2)) = N3.frac (11196341343061643899666634562205896000390625) (21018946786175308543538566771872695798316061148641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21018946786175308543538566771872695798316061148641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21018946786175308543538566771872695798316061148641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11196341343061643899666634562205896000390625 : Int) * 21018946786175308543538566771872695798316061148641 = (11196341343061643899666634562205896000390625 : Int) * 21018946786175308543538566771872695798316061148641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F02LogP1 * (q11EdgeS005G006082F02LogY ^ 2)) = q11EdgeS005G006082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 1 q11EdgeS005G006082F02LogP1 q11EdgeS005G006082F02LogP2 q11EdgeS005G006082F02LogP1_exact hBridge19
theorem q11EdgeS005G006082F02LogP3_exact : (q11EdgeS005G006082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F02LogP3 := by
  have hBridge1 : q11EdgeS005G006082F02LogP3 = N3.frac (37464004376653008828564115003799981421823149124472635500244140625) (96364356588398209354310532253928264654445566675525294058997469573277188689) := by simp only [q11EdgeS005G006082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F02LogP2 = N3.frac (11196341343061643899666634562205896000390625) (21018946786175308543538566771872695798316061148641) := by simp only [q11EdgeS005G006082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge10 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge9.trans hBridge8
  have hInt11 : (21018946786175308543538566771872695798316061148641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (96364356588398209354310532253928264654445566675525294058997469573277188689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11196341343061643899666634562205896000390625 : Int) * (3346093445058228480625 : Int) * (96364356588398209354310532253928264654445566675525294058997469573277188689 : Int) = (37464004376653008828564115003799981421823149124472635500244140625 : Int) * 21018946786175308543538566771872695798316061148641 * 4584642492733245666454129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F02LogP2 * (q11EdgeS005G006082F02LogY ^ 2)) = N3.frac (37464004376653008828564115003799981421823149124472635500244140625) (96364356588398209354310532253928264654445566675525294058997469573277188689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96364356588398209354310532253928264654445566675525294058997469573277188689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (96364356588398209354310532253928264654445566675525294058997469573277188689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37464004376653008828564115003799981421823149124472635500244140625 : Int) * 96364356588398209354310532253928264654445566675525294058997469573277188689 = (37464004376653008828564115003799981421823149124472635500244140625 : Int) * 96364356588398209354310532253928264654445566675525294058997469573277188689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F02LogP2 * (q11EdgeS005G006082F02LogY ^ 2)) = q11EdgeS005G006082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 2 q11EdgeS005G006082F02LogP2 q11EdgeS005G006082F02LogP3 q11EdgeS005G006082F02LogP2_exact hBridge19
theorem q11EdgeS005G006082F02LogP4_exact : (q11EdgeS005G006082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F02LogP4 := by
  have hBridge1 : q11EdgeS005G006082F02LogP4 = N3.frac (125358059470351415933766368903363267443753258254251363920212055414539356250152587890625) (441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881) := by simp only [q11EdgeS005G006082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F02LogP3 = N3.frac (37464004376653008828564115003799981421823149124472635500244140625) (96364356588398209354310532253928264654445566675525294058997469573277188689) := by simp only [q11EdgeS005G006082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge10 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge9.trans hBridge8
  have hInt11 : (96364356588398209354310532253928264654445566675525294058997469573277188689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37464004376653008828564115003799981421823149124472635500244140625 : Int) * (3346093445058228480625 : Int) * (441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881 : Int) = (125358059470351415933766368903363267443753258254251363920212055414539356250152587890625 : Int) * 96364356588398209354310532253928264654445566675525294058997469573277188689 * 4584642492733245666454129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F02LogP3 * (q11EdgeS005G006082F02LogY ^ 2)) = N3.frac (125358059470351415933766368903363267443753258254251363920212055414539356250152587890625) (441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125358059470351415933766368903363267443753258254251363920212055414539356250152587890625 : Int) * 441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881 = (125358059470351415933766368903363267443753258254251363920212055414539356250152587890625 : Int) * 441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F02LogP3 * (q11EdgeS005G006082F02LogY ^ 2)) = q11EdgeS005G006082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 3 q11EdgeS005G006082F02LogP3 q11EdgeS005G006082F02LogP4 q11EdgeS005G006082F02LogP3_exact hBridge19
theorem q11EdgeS005G006082F02LogP5_exact : (q11EdgeS005G006082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F02LogP5 := by
  have hBridge1 : q11EdgeS005G006082F02LogP5 = N3.frac (419459781078962454039501156333636298942290774157627912071269358500474789357752285839318672070407867431640625) (2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649) := by simp only [q11EdgeS005G006082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F02LogP4 = N3.frac (125358059470351415933766368903363267443753258254251363920212055414539356250152587890625) (441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881) := by simp only [q11EdgeS005G006082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge10 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge9.trans hBridge8
  have hInt11 : (441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (125358059470351415933766368903363267443753258254251363920212055414539356250152587890625 : Int) * (3346093445058228480625 : Int) * (2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649 : Int) = (419459781078962454039501156333636298942290774157627912071269358500474789357752285839318672070407867431640625 : Int) * 441796124000069331691567331318837602663802640916349827860676614817048776093182002870716268296146881 * 4584642492733245666454129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F02LogP4 * (q11EdgeS005G006082F02LogY ^ 2)) = N3.frac (419459781078962454039501156333636298942290774157627912071269358500474789357752285839318672070407867431640625) (2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (419459781078962454039501156333636298942290774157627912071269358500474789357752285839318672070407867431640625 : Int) * 2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649 = (419459781078962454039501156333636298942290774157627912071269358500474789357752285839318672070407867431640625 : Int) * 2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F02LogP4 * (q11EdgeS005G006082F02LogY ^ 2)) = q11EdgeS005G006082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 4 q11EdgeS005G006082F02LogP4 q11EdgeS005G006082F02LogP5 q11EdgeS005G006082F02LogP4_exact hBridge19
theorem q11EdgeS005G006082F02LogP6_exact : (q11EdgeS005G006082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F02LogP6 := by
  have hBridge1 : q11EdgeS005G006082F02LogP6 = N3.frac (1403551623933875800598211697128042198971097829961572039666864460881794833518331758906129367050440572849294154052793979644775390625) (9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721) := by simp only [q11EdgeS005G006082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082F02LogP5 = N3.frac (419459781078962454039501156333636298942290774157627912071269358500474789357752285839318672070407867431640625) (2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649) := by simp only [q11EdgeS005G006082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge10 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge9.trans hBridge8
  have hInt11 : (2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (419459781078962454039501156333636298942290774157627912071269358500474789357752285839318672070407867431640625 : Int) * (3346093445058228480625 : Int) * (9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721 : Int) = (1403551623933875800598211697128042198971097829961572039666864460881794833518331758906129367050440572849294154052793979644775390625 : Int) * 2025477283215563962398483678401770953188365494762470981538321273496346835532089570241933445498760342331385865197728632921649 * 4584642492733245666454129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082F02LogP5 * (q11EdgeS005G006082F02LogY ^ 2)) = N3.frac (1403551623933875800598211697128042198971097829961572039666864460881794833518331758906129367050440572849294154052793979644775390625) (9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1403551623933875800598211697128042198971097829961572039666864460881794833518331758906129367050440572849294154052793979644775390625 : Int) * 9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721 = (1403551623933875800598211697128042198971097829961572039666864460881794833518331758906129367050440572849294154052793979644775390625 : Int) * 9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082F02LogP5 * (q11EdgeS005G006082F02LogY ^ 2)) = q11EdgeS005G006082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02LogY ^ 2) 5 q11EdgeS005G006082F02LogP5 q11EdgeS005G006082F02LogP6 q11EdgeS005G006082F02LogP5_exact hBridge19
def q11EdgeS005G006082F02LogPositive : QI := ⟨((2989070917695 : Rat) / 1099511627776), ((2989070917697 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082F02LogPositive_exact : logPos q11EdgeS005G006082F02LogArgument q11EdgeS005G006082F02LogK = q11EdgeS005G006082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082F02LogArgument q11EdgeS005G006082F02LogK q11EdgeS005G006082F02LogDown q11EdgeS005G006082F02LogUp q11EdgeS005G006082F02LogY q11EdgeS005G006082F02LogH0 q11EdgeS005G006082F02LogP6 q11EdgeS005G006082F02LogPositive
    q11EdgeS005G006082F02LogDown_exact q11EdgeS005G006082F02LogUp_exact q11EdgeS005G006082F02LogY_exact q11EdgeS005G006082F02LogH0_exact q11EdgeS005G006082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F02LogDown = N3.frac (1041666200601) (1099511627776) := by simp only [q11EdgeS005G006082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F02LogUp = N3.frac (520833100301) (549755813888) := by simp only [q11EdgeS005G006082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F02LogY = N3.frac (-57845427175) (2141177828377) := by simp only [q11EdgeS005G006082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082F02LogH0 = N3.frac (200571056019043722863327987291005808955597495756068475873946423787777143873394324197454099227335735882596578961892688560203876) (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251) := by simp only [q11EdgeS005G006082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F02LogP6 = N3.frac (1403551623933875800598211697128042198971097829961572039666864460881794833518331758906129367050440572849294154052793979644775390625) (9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721) := by simp only [q11EdgeS005G006082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1041666200601 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2141177828377 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-57845427175 : Int) * 1 < (0 : Int) * 2141177828377 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G006082F02LogY) = N3.frac (57845427175) (2141177828377) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57845427175) (2141177828377))
  have hInt18 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-57845427175 : Int) * (200571056019043722863327987291005808955597495756068475873946423787777143873394324197454099227335735882596578961892688560203876 : Int) * (429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 : Int) = (-11602118414362439084031521566981202054442977749370030585479612337067550431057928800422171417260073079271774758244300616274228912310730300 : Int) * 2141177828377 * 200522251038340832277449884161775324365648183981484627172293806076138336717676867453951411104377273890807200654575134659243251 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0) = N3.frac (-11602118414362439084031521566981202054442977749370030585479612337067550431057928800422171417260073079271774758244300616274228912310730300) (429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-11602118414362439084031521566981202054442977749370030585479612337067550431057928800422171417260073079271774758244300616274228912310730300 : Int) * (429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 : Int) = (-23204236828724878168063043133962404108885955498740061170959224674135100862115857600844342834520146158543549516488601232548457824621460600 : Int) * 1 * 429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) = N3.frac (-23204236828724878168063043133962404108885955498740061170959224674135100862115857600844342834520146158543549516488601232548457824621460600) (429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19883168351684855433006481001290840524073355746712062376338191645521545303914107757382354913498957311817616156070720080867975240781822803814781987552880374085817 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57845427175 : Int) * (1403551623933875800598211697128042198971097829961572039666864460881794833518331758906129367050440572849294154052793979644775390625 : Int) * (19883168351684855433006481001290840524073355746712062376338191645521545303914107757382354913498957311817616156070720080867975240781822803814781987552880374085817 : Int) = (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375 : Int) * 2141177828377 * 9286089220695965378175073300693097728878620679853603630736542017253631380031966558879528767846635373593750205891762229310166796819591353163309538721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) = N3.frac (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375) (19883168351684855433006481001290840524073355746712062376338191645521545303914107757382354913498957311817616156070720080867975240781822803814781987552880374085817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2141177828377 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-57845427175 : Int) * (-57845427175 : Int) * (4584642492733245666454129 : Int) = (3346093445058228480625 : Int) * 2141177828377 * 2141177828377 := by decide +kernel
  have hBridge37 : (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) = N3.frac (3346093445058228480625) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G006082F02LogY ^ 2) = (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogY) := pow_two q11EdgeS005G006082F02LogY
  have hBridge39 : (q11EdgeS005G006082F02LogY ^ 2) = N3.frac (3346093445058228480625) (4584642492733245666454129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4584642492733245666454129 - (3346093445058228480625 : Int) * 1) * (4584642492733245666454129 : Int) = (4581296399288187437973504 : Int) * 1 * 4584642492733245666454129 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2)) = N3.frac (4581296399288187437973504) (4584642492733245666454129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19883168351684855433006481001290840524073355746712062376338191645521545303914107757382354913498957311817616156070720080867975240781822803814781987552880374085817 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4584642492733245666454129 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (19868656655430673160823761034049522257129805313095318277742866195288875264087417653215543546787688044601336001386068194504726184632168763421634882388417621000192 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4581296399288187437973504 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375 : Int) * 4584642492733245666454129 * (19868656655430673160823761034049522257129805313095318277742866195288875264087417653215543546787688044601336001386068194504726184632168763421634882388417621000192 : Int) = (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375 : Int) * 19883168351684855433006481001290840524073355746712062376338191645521545303914107757382354913498957311817616156070720080867975240781822803814781987552880374085817 * (4581296399288187437973504 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))) = N3.frac (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375) (19868656655430673160823761034049522257129805313095318277742866195288875264087417653215543546787688044601336001386068194504726184632168763421634882388417621000192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19868656655430673160823761034049522257129805313095318277742866195288875264087417653215543546787688044601336001386068194504726184632168763421634882388417621000192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (9934328327715336580411880517024761128564902656547659138871433097644437632043708826607771773393844022300668000693034097252363092316084381710817441194208810500096 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375 : Int) * (9934328327715336580411880517024761128564902656547659138871433097644437632043708826607771773393844022300668000693034097252363092316084381710817441194208810500096 : Int) = (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375 : Int) * 1 * 19868656655430673160823761034049522257129805313095318277742866195288875264087417653215543546787688044601336001386068194504726184632168763421634882388417621000192 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2)))) = N3.frac (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375) (9934328327715336580411880517024761128564902656547659138871433097644437632043708826607771773393844022300668000693034097252363092316084381710817441194208810500096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G006082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G006082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G006082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G006082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((520833100301 : Int) * 1099511627776 - (1041666200601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G006082F02LogUp - q11EdgeS005G006082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1041666200601 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1041666200601 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1041666200601 : Int) = (1 : Int) * 1099511627776 * (1041666200601 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082F02LogUp - q11EdgeS005G006082F02LogDown) / q11EdgeS005G006082F02LogDown) = N3.frac (1) (1041666200601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9934328327715336580411880517024761128564902656547659138871433097644437632043708826607771773393844022300668000693034097252363092316084381710817441194208810500096 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-23204236828724878168063043133962404108885955498740061170959224674135100862115857600844342834520146158543549516488601232548457824621460600 : Int) * 9934328327715336580411880517024761128564902656547659138871433097644437632043708826607771773393844022300668000693034097252363092316084381710817441194208810500096 - (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375 : Int) * 429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627) * (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 : Int) = (-17717581105277938948489502477488787320877147890933816276748361407839555452751308360257579447081694077375923020380585372909069579261761346404317397113605732724775 : Int) * 429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 * 9934328327715336580411880517024761128564902656547659138871433097644437632043708826607771773393844022300668000693034097252363092316084381710817441194208810500096 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))))) = N3.frac (-17717581105277938948489502477488787320877147890933816276748361407839555452751308360257579447081694077375923020380585372909069579261761346404317397113605732724775) (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G006082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-17717581105277938948489502477488787320877147890933816276748361407839555452751308360257579447081694077375923020380585372909069579261761346404317397113605732724775 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168) * (156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 : Int) = (424970645657346762417764000138323564904632472055171350529508179730567239750561521071735882117184017700926813383310677305302506905558349367609820923599190361455516824603470833837 : Int) * 327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))))) + ((q11EdgeS005G006082F02LogK : Rat) * L2.lo)) = N3.frac (424970645657346762417764000138323564904632472055171350529508179730567239750561521071735882117184017700926813383310677305302506905558349367609820923599190361455516824603470833837) (156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9934328327715336580411880517024761128564902656547659138871433097644437632043708826607771773393844022300668000693034097252363092316084381710817441194208810500096 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-23204236828724878168063043133962404108885955498740061170959224674135100862115857600844342834520146158543549516488601232548457824621460600 : Int) * 9934328327715336580411880517024761128564902656547659138871433097644437632043708826607771773393844022300668000693034097252363092316084381710817441194208810500096 + (81189043248619999638998676161453321670909499452842648469065819432533499325575908787294163962845104708419127238414125254820287227630615234375 : Int) * 429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627) * (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 : Int) = (-17717581105277938943131025623079867344703235264277897046468334443951940653792964277710368491593684097414508198832808462153407181526429079586178440089985127256025 : Int) * 429353798019542256620996930116960295978223353675469011585181537915913851331392157203459751476145294588429903321157679739260810066373533627 * 9934328327715336580411880517024761128564902656547659138871433097644437632043708826607771773393844022300668000693034097252363092316084381710817441194208810500096 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))))) = N3.frac (-17717581105277938943131025623079867344703235264277897046468334443951940653792964277710368491593684097414508198832808462153407181526429079586178440089985127256025) (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1041666200601 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-17717581105277938943131025623079867344703235264277897046468334443951940653792964277710368491593684097414508198832808462153407181526429079586178440089985127256025 : Int) * 1041666200601 + (1 : Int) * 327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168) * (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 : Int) = (-17717581104963219280896175735322688245948036642213777642569525987039761483903371276849058987877033353838216911041603390835593588892510447232123286383673231773657 : Int) * 327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 * 1041666200601 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))))) + ((q11EdgeS005G006082F02LogUp - q11EdgeS005G006082F02LogDown) / q11EdgeS005G006082F02LogDown)) = N3.frac (-17717581104963219280896175735322688245948036642213777642569525987039761483903371276849058987877033353838216911041603390835593588892510447232123286383673231773657) (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G006082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-17717581104963219280896175735322688245948036642213777642569525987039761483903371276849058987877033353838216911041603390835593588892510447232123286383673231773657 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168) * (156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 : Int) = (424970645657496832450315125703578025956355704075057036976246137957469288326525002141442601623750270547000885259563313925355399669869534918304051021806499912378361664766527952723 : Int) * 327832834814606107153592057061817117242641787666072751582757292222266441857442391278056468521996852735922044022870125209327982046430784596456975559408890746503168 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))))) + ((q11EdgeS005G006082F02LogUp - q11EdgeS005G006082F02LogDown) / q11EdgeS005G006082F02LogDown)) + ((q11EdgeS005G006082F02LogK : Rat) * L2.hi)) = N3.frac (424970645657496832450315125703578025956355704075057036976246137957469288326525002141442601623750270547000885259563313925355399669869534918304051021806499912378361664766527952723) (156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2989070917695 : Int) * 156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 ≤ (424970645657346762417764000138323564904632472055171350529508179730567239750561521071735882117184017700926813383310677305302506905558349367609820923599190361455516824603470833837 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (424970645657346762417764000138323564904632472055171350529508179730567239750561521071735882117184017700926813383310677305302506905558349367609820923599190361455516824603470833837 : Int) * 1099511627776 < ((2989070917695 : Int)+1) * 156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))))) + ((q11EdgeS005G006082F02LogK : Rat) * L2.lo))) = N3.frac (2989070917695) 1099511627776 := root129_rdn_cert (2989070917695 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2989070917697 : Int)-1) * 156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 < (424970645657496832450315125703578025956355704075057036976246137957469288326525002141442601623750270547000885259563313925355399669869534918304051021806499912378361664766527952723 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (424970645657496832450315125703578025956355704075057036976246137957469288326525002141442601623750270547000885259563313925355399669869534918304051021806499912378361664766527952723 : Int) * 1099511627776 ≤ (2989070917697 : Int) * 156322877318671277596279171496304091092415708382641197005633016692288609436722942008045419941900659912072202693400442700065604232039825723865974216179318784000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))))) + ((q11EdgeS005G006082F02LogUp - q11EdgeS005G006082F02LogDown) / q11EdgeS005G006082F02LogDown)) + ((q11EdgeS005G006082F02LogK : Rat) * L2.hi))) = N3.frac (2989070917697) 1099511627776 := root129_rup_cert (2989070917697 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G006082F02LogPositive.lo = N3.frac (2989070917695) (1099511627776) := by simp only [q11EdgeS005G006082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G006082F02LogPositive.hi = N3.frac (2989070917697) (1099511627776) := by simp only [q11EdgeS005G006082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2989070917695 : Int) * 1099511627776 = (2989070917695 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))))) + ((q11EdgeS005G006082F02LogK : Rat) * L2.lo))) = q11EdgeS005G006082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2989070917697 : Int) * 1099511627776 = (2989070917697 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G006082F02LogY * q11EdgeS005G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082F02LogY) * q11EdgeS005G006082F02LogP6) / ((1 : Rat) - (q11EdgeS005G006082F02LogY ^ 2))))) + ((q11EdgeS005G006082F02LogUp - q11EdgeS005G006082F02LogDown) / q11EdgeS005G006082F02LogDown)) + ((q11EdgeS005G006082F02LogK : Rat) * L2.hi))) = q11EdgeS005G006082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G006082F02LogValue : QI := ⟨((2989070917695 : Rat) / 1099511627776), ((2989070917697 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082F02LogValue_exact : logI q11EdgeS005G006082F02LogArgument = q11EdgeS005G006082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082F02LogArgument q11EdgeS005G006082F02LogK q11EdgeS005G006082F02LogPositive q11EdgeS005G006082F02LogValue q11EdgeS005G006082F02LogK_exact q11EdgeS005G006082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F02LogArgument = N3.frac (1315201794714437460588705456866066026664000441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (1315201794714437460588705456866066026664000441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F02LogPositive.lo = N3.frac (2989070917695) (1099511627776) := by simp only [q11EdgeS005G006082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082F02LogPositive.hi = N3.frac (2989070917697) (1099511627776) := by simp only [q11EdgeS005G006082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082F02LogValue.lo = N3.frac (2989070917695) (1099511627776) := by simp only [q11EdgeS005G006082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082F02LogValue.hi = N3.frac (2989070917697) (1099511627776) := by simp only [q11EdgeS005G006082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2989070917695 : Int) * 1099511627776 = (2989070917695 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082F02LogPositive.lo = q11EdgeS005G006082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2989070917697 : Int) * 1099511627776 = (2989070917697 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082F02LogPositive.hi = q11EdgeS005G006082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082F02AtanMagnitude : Rat := ((34670831238143492000021 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082F02AtanReduced : Rat := ((10636505815850000000000 : Rat) / 34670831238143492000021)
def q11EdgeS005G006082F02AtanRatio : Rat := ((7875192025256507999979 : Rat) / 149319830768423968000084)
def q11EdgeS005G006082F02AtanDown : Rat := ((57988715619 : Rat) / 1099511627776)
def q11EdgeS005G006082F02AtanUp : Rat := ((14497178905 : Rat) / 274877906944)
def q11EdgeS005G006082F02AtanIndex : Nat := 1
theorem q11EdgeS005G006082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082F02AtanArgument = q11EdgeS005G006082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082F02AtanArgument = N3.frac (34670831238143492000021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (34670831238143492000021 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082F02AtanMagnitude = N3.frac (34670831238143492000021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34670831238143492000021 : Int) * 10636505815850000000000 = (34670831238143492000021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082F02AtanArgument = q11EdgeS005G006082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082F02AtanMagnitude = q11EdgeS005G006082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G006082F02AtanMagnitude = N3.frac (34670831238143492000021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 10636505815850000000000 < (34670831238143492000021 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 10636505815850000000000 * (34670831238143492000021 : Int) = (10636505815850000000000 : Int) * 1 * (34670831238143492000021 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G006082F02AtanMagnitude) = N3.frac (10636505815850000000000) (34670831238143492000021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G006082F02AtanReduced = N3.frac (10636505815850000000000) (34670831238143492000021) := by simp only [q11EdgeS005G006082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (10636505815850000000000 : Int) * 34670831238143492000021 = (10636505815850000000000 : Int) * 34670831238143492000021 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G006082F02AtanMagnitude) = q11EdgeS005G006082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G006082F02AtanIndex_exact : atIdx q11EdgeS005G006082F02AtanReduced = q11EdgeS005G006082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G006082F02AtanReduced = N3.frac (10636505815850000000000) (34670831238143492000021) := by simp only [q11EdgeS005G006082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (34670831238143492000021 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 34670831238143492000021 ≤ (10636505815850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (34670831238143492000021 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (10636505815850000000000 : Int) * 8 < (3 : Int) * 34670831238143492000021 := by decide +kernel
  have hBridge25 : q11EdgeS005G006082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G006082F02AtanIndex]
theorem q11EdgeS005G006082F02AtanRatio_exact : (q11EdgeS005G006082F02AtanReduced - (q11EdgeS005G006082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082F02AtanReduced * ((q11EdgeS005G006082F02AtanIndex : Rat) / 4)) = q11EdgeS005G006082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G006082F02AtanReduced = N3.frac (10636505815850000000000) (34670831238143492000021) := by simp only [q11EdgeS005G006082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G006082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G006082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (138683324952573968000084 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10636505815850000000000 : Int) * 4 - (1 : Int) * 34670831238143492000021) * (138683324952573968000084 : Int) = (7875192025256507999979 : Int) * 34670831238143492000021 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082F02AtanReduced - ((q11EdgeS005G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (7875192025256507999979) (138683324952573968000084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10636505815850000000000 : Int) * (1 : Int) * (34670831238143492000021 : Int) = (2659126453962500000000 : Int) * 34670831238143492000021 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082F02AtanReduced * ((q11EdgeS005G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2659126453962500000000) (34670831238143492000021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 34670831238143492000021 + (2659126453962500000000 : Int) * 1) * (34670831238143492000021 : Int) = (37329957692105992000021 : Int) * 1 * 34670831238143492000021 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082F02AtanReduced * ((q11EdgeS005G006082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37329957692105992000021) (34670831238143492000021) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (138683324952573968000084 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (34670831238143492000021 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (149319830768423968000084 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37329957692105992000021 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (7875192025256507999979 : Int) * 34670831238143492000021 * (149319830768423968000084 : Int) = (7875192025256507999979 : Int) * 138683324952573968000084 * (37329957692105992000021 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082F02AtanReduced - ((q11EdgeS005G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F02AtanReduced * ((q11EdgeS005G006082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7875192025256507999979) (149319830768423968000084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082F02AtanRatio = N3.frac (7875192025256507999979) (149319830768423968000084) := by simp only [q11EdgeS005G006082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (149319830768423968000084 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (149319830768423968000084 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (7875192025256507999979 : Int) * 149319830768423968000084 = (7875192025256507999979 : Int) * 149319830768423968000084 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082F02AtanReduced - ((q11EdgeS005G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082F02AtanReduced * ((q11EdgeS005G006082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082F02AtanDown_exact : rdn q11EdgeS005G006082F02AtanRatio = q11EdgeS005G006082F02AtanDown := by
  have hBridge1 : q11EdgeS005G006082F02AtanRatio = N3.frac (7875192025256507999979) (149319830768423968000084) := by simp only [q11EdgeS005G006082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (149319830768423968000084 : Nat) := by decide +kernel
  have hInt3 : (57988715619 : Int) * 149319830768423968000084 ≤ (7875192025256507999979 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (7875192025256507999979 : Int) * 1099511627776 < ((57988715619 : Int)+1) * 149319830768423968000084 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082F02AtanRatio) = N3.frac (57988715619) 1099511627776 := root129_rdn_cert (57988715619 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (57988715619 : Int) * 1099511627776 = (57988715619 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082F02AtanRatio) = q11EdgeS005G006082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082F02AtanUp_exact : rup q11EdgeS005G006082F02AtanRatio = q11EdgeS005G006082F02AtanUp := by
  have hBridge1 : q11EdgeS005G006082F02AtanRatio = N3.frac (7875192025256507999979) (149319830768423968000084) := by simp only [q11EdgeS005G006082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (149319830768423968000084 : Nat) := by decide +kernel
  have hInt3 : ((57988715620 : Int)-1) * 149319830768423968000084 < (7875192025256507999979 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (7875192025256507999979 : Int) * 1099511627776 ≤ (57988715620 : Int) * 149319830768423968000084 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082F02AtanRatio) = N3.frac (57988715620) 1099511627776 := root129_rup_cert (57988715620 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082F02AtanUp = N3.frac (14497178905) (274877906944) := by simp only [q11EdgeS005G006082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (57988715620 : Int) * 274877906944 = (14497178905 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082F02AtanRatio) = q11EdgeS005G006082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082F02AtanH0 : Rat := ((993245963093159514354411387675170137681113865189200551082994154870179762496979625026864479108169849349987231986979160920357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G006082F02AtanH1 : Rat := ((820985275384493193897901879056816923347833585115062525278886571012512650813729326812370309382364169 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G006082F02AtanH2 : Rat := ((135777505612858908828805478804693745315733458851443918961849375871183097877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G006082F02AtanH3 : Rat := ((16041816742382336936312331611862119484293381313975 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G006082F02AtanH4 : Rat := ((13267919795508649630789487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G006082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082F02AtanP1 : Rat := ((3362691139141254553161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G006082F02AtanP2 : Rat := ((11307691697259108189535751129546713775091921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G006082F02AtanP3 : Rat := ((38024274674514336633972887862786203719909463735964591752556112281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G006082F02AtanP4 : Rat := ((127863891520262570855943367718351988187635017074101295603471731460932877578831999470241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G006082F02AtanP5 : Rat := ((429966775031305542832761674535970260069770263471954467676372833156786085375919197938843934531956081171981801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G006082F02AtanP6 : Rat := ((1445845464522912361166435918100213426792326577850577022717457014503613629516902394433575425568997738671414531213186273493079022961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G006082F02AtanH6_exact : hsum (-q11EdgeS005G006082F02AtanDown ^ 2) 6 0 = q11EdgeS005G006082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge8 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (-3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082F02AtanH5_exact : hsum (-q11EdgeS005G006082F02AtanDown ^ 2) 5 1 = q11EdgeS005G006082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge8 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (-3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3362691139141254553161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH6)) = q11EdgeS005G006082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F02AtanDown ^ 2) 5 0 q11EdgeS005G006082F02AtanH6 q11EdgeS005G006082F02AtanH5 q11EdgeS005G006082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ab4184bb0cf0f2f : q11EdgeS005G006082F02AtanH4 = N3.frac (13267919795508649630789487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanH4_exact : hsum (-q11EdgeS005G006082F02AtanDown ^ 2) 4 2 = q11EdgeS005G006082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge8 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (-3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F02AtanH4 = N3.frac (13267919795508649630789487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ab4184bb0cf0f2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3362691139141254553161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3362691139141254553161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH5) = N3.frac (-3362691139141254553161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3362691139141254553161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267919795508649630789487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH5)) = N3.frac (13267919795508649630789487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267919795508649630789487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267919795508649630789487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH5)) = q11EdgeS005G006082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F02AtanDown ^ 2) 4 1 q11EdgeS005G006082F02AtanH5 q11EdgeS005G006082F02AtanH4 q11EdgeS005G006082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6aae9808a8e0b617 : q11EdgeS005G006082F02AtanH3 = N3.frac (16041816742382336936312331611862119484293381313975) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanH3_exact : hsum (-q11EdgeS005G006082F02AtanDown ^ 2) 3 3 = q11EdgeS005G006082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge8 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (-3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F02AtanH3 = N3.frac (16041816742382336936312331611862119484293381313975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6aae9808a8e0b617
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F02AtanH4 = N3.frac (13267919795508649630789487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ab4184bb0cf0f2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3362691139141254553161 : Int) * (13267919795508649630789487 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4957324036799309132600221145284818845982379823 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH4) = N3.frac (-4957324036799309132600221145284818845982379823) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4957324036799309132600221145284818845982379823 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16041816742382336936312331611862119484293381313975 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH4)) = N3.frac (16041816742382336936312331611862119484293381313975) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16041816742382336936312331611862119484293381313975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16041816742382336936312331611862119484293381313975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH4)) = q11EdgeS005G006082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F02AtanDown ^ 2) 3 2 q11EdgeS005G006082F02AtanH4 q11EdgeS005G006082F02AtanH3 q11EdgeS005G006082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c3096fca25c93ecc : q11EdgeS005G006082F02AtanH2 = N3.frac (135777505612858908828805478804693745315733458851443918961849375871183097877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanH2_exact : hsum (-q11EdgeS005G006082F02AtanDown ^ 2) 2 4 = q11EdgeS005G006082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge8 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (-3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F02AtanH2 = N3.frac (135777505612858908828805478804693745315733458851443918961849375871183097877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3096fca25c93ecc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F02AtanH3 = N3.frac (16041816742382336936312331611862119484293381313975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6aae9808a8e0b617
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3362691139141254553161 : Int) * (16041816742382336936312331611862119484293381313975 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-53943675015336909821685750502196080596560241595748162702860325669724975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH3) = N3.frac (-53943675015336909821685750502196080596560241595748162702860325669724975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-53943675015336909821685750502196080596560241595748162702860325669724975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135777505612858908828805478804693745315733458851443918961849375871183097877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH3)) = N3.frac (135777505612858908828805478804693745315733458851443918961849375871183097877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135777505612858908828805478804693745315733458851443918961849375871183097877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135777505612858908828805478804693745315733458851443918961849375871183097877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH3)) = q11EdgeS005G006082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F02AtanDown ^ 2) 2 3 q11EdgeS005G006082F02AtanH3 q11EdgeS005G006082F02AtanH2 q11EdgeS005G006082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_35ef6e4a1a454aea : q11EdgeS005G006082F02AtanH1 = N3.frac (820985275384493193897901879056816923347833585115062525278886571012512650813729326812370309382364169) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanH1_exact : hsum (-q11EdgeS005G006082F02AtanDown ^ 2) 1 5 = q11EdgeS005G006082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge8 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (-3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F02AtanH1 = N3.frac (820985275384493193897901879056816923347833585115062525278886571012512650813729326812370309382364169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35ef6e4a1a454aea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F02AtanH2 = N3.frac (135777505612858908828805478804693745315733458851443918961849375871183097877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3096fca25c93ecc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3362691139141254553161 : Int) * (135777505612858908828805478804693745315733458851443918961849375871183097877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-456577815019062608060492606153546924735885330749597050241482666347314537272428315490031362739197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH2) = N3.frac (-456577815019062608060492606153546924735885330749597050241482666347314537272428315490031362739197) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-456577815019062608060492606153546924735885330749597050241482666347314537272428315490031362739197 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820985275384493193897901879056816923347833585115062525278886571012512650813729326812370309382364169 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH2)) = N3.frac (820985275384493193897901879056816923347833585115062525278886571012512650813729326812370309382364169) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820985275384493193897901879056816923347833585115062525278886571012512650813729326812370309382364169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820985275384493193897901879056816923347833585115062525278886571012512650813729326812370309382364169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH2)) = q11EdgeS005G006082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F02AtanDown ^ 2) 1 4 q11EdgeS005G006082F02AtanH2 q11EdgeS005G006082F02AtanH1 q11EdgeS005G006082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5cfeecfa30115738 : q11EdgeS005G006082F02AtanH0 = N3.frac (993245963093159514354411387675170137681113865189200551082994154870179762496979625026864479108169849349987231986979160920357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanH0_exact : hsum (-q11EdgeS005G006082F02AtanDown ^ 2) 0 6 = q11EdgeS005G006082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge8 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (-3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082F02AtanH0 = N3.frac (993245963093159514354411387675170137681113865189200551082994154870179762496979625026864479108169849349987231986979160920357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cfeecfa30115738
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082F02AtanH1 = N3.frac (820985275384493193897901879056816923347833585115062525278886571012512650813729326812370309382364169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35ef6e4a1a454aea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3362691139141254553161 : Int) * (820985275384493193897901879056816923347833585115062525278886571012512650813729326812370309382364169 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-920239970300292663117493545989433935822865050050501356809697397969571979504234905548981904683215752835489222528624029403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH1) = N3.frac (-920239970300292663117493545989433935822865050050501356809697397969571979504234905548981904683215752835489222528624029403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-920239970300292663117493545989433935822865050050501356809697397969571979504234905548981904683215752835489222528624029403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993245963093159514354411387675170137681113865189200551082994154870179762496979625026864479108169849349987231986979160920357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH1)) = N3.frac (993245963093159514354411387675170137681113865189200551082994154870179762496979625026864479108169849349987231986979160920357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993245963093159514354411387675170137681113865189200551082994154870179762496979625026864479108169849349987231986979160920357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993245963093159514354411387675170137681113865189200551082994154870179762496979625026864479108169849349987231986979160920357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082F02AtanDown ^ 2)) * q11EdgeS005G006082F02AtanH1)) = q11EdgeS005G006082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082F02AtanDown ^ 2) 0 5 q11EdgeS005G006082F02AtanH1 q11EdgeS005G006082F02AtanH0 q11EdgeS005G006082F02AtanH1_exact hBridge33
theorem q11EdgeS005G006082F02AtanP0_exact : (q11EdgeS005G006082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G006082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6ec2cdd756106805 : q11EdgeS005G006082F02AtanP1 = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanP1_exact : (q11EdgeS005G006082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G006082F02AtanP1 = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6ec2cdd756106805
  have hBridge2 : q11EdgeS005G006082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge10 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3362691139141254553161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F02AtanP0 * (q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3362691139141254553161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3362691139141254553161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F02AtanP0 * (q11EdgeS005G006082F02AtanDown ^ 2)) = q11EdgeS005G006082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02AtanDown ^ 2) 0 q11EdgeS005G006082F02AtanP0 q11EdgeS005G006082F02AtanP1 q11EdgeS005G006082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_61635a38997f2a8d : q11EdgeS005G006082F02AtanP2 = N3.frac (11307691697259108189535751129546713775091921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanP2_exact : (q11EdgeS005G006082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G006082F02AtanP2 = N3.frac (11307691697259108189535751129546713775091921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61635a38997f2a8d
  have hBridge2 : q11EdgeS005G006082F02AtanP1 = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6ec2cdd756106805
  have hBridge3 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge10 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3362691139141254553161 : Int) * (3362691139141254553161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11307691697259108189535751129546713775091921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F02AtanP1 * (q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (11307691697259108189535751129546713775091921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11307691697259108189535751129546713775091921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11307691697259108189535751129546713775091921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F02AtanP1 * (q11EdgeS005G006082F02AtanDown ^ 2)) = q11EdgeS005G006082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02AtanDown ^ 2) 1 q11EdgeS005G006082F02AtanP1 q11EdgeS005G006082F02AtanP2 q11EdgeS005G006082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a012d0b424435f9a : q11EdgeS005G006082F02AtanP3 = N3.frac (38024274674514336633972887862786203719909463735964591752556112281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanP3_exact : (q11EdgeS005G006082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G006082F02AtanP3 = N3.frac (38024274674514336633972887862786203719909463735964591752556112281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a012d0b424435f9a
  have hBridge2 : q11EdgeS005G006082F02AtanP2 = N3.frac (11307691697259108189535751129546713775091921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61635a38997f2a8d
  have hBridge3 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge10 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11307691697259108189535751129546713775091921 : Int) * (3362691139141254553161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (38024274674514336633972887862786203719909463735964591752556112281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F02AtanP2 * (q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (38024274674514336633972887862786203719909463735964591752556112281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38024274674514336633972887862786203719909463735964591752556112281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (38024274674514336633972887862786203719909463735964591752556112281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F02AtanP2 * (q11EdgeS005G006082F02AtanDown ^ 2)) = q11EdgeS005G006082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02AtanDown ^ 2) 2 q11EdgeS005G006082F02AtanP2 q11EdgeS005G006082F02AtanP3 q11EdgeS005G006082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ad1ea7d74962889 : q11EdgeS005G006082F02AtanP4 = N3.frac (127863891520262570855943367718351988187635017074101295603471731460932877578831999470241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanP4_exact : (q11EdgeS005G006082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G006082F02AtanP4 = N3.frac (127863891520262570855943367718351988187635017074101295603471731460932877578831999470241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ad1ea7d74962889
  have hBridge2 : q11EdgeS005G006082F02AtanP3 = N3.frac (38024274674514336633972887862786203719909463735964591752556112281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a012d0b424435f9a
  have hBridge3 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge10 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38024274674514336633972887862786203719909463735964591752556112281 : Int) * (3362691139141254553161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (127863891520262570855943367718351988187635017074101295603471731460932877578831999470241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F02AtanP3 * (q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (127863891520262570855943367718351988187635017074101295603471731460932877578831999470241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127863891520262570855943367718351988187635017074101295603471731460932877578831999470241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (127863891520262570855943367718351988187635017074101295603471731460932877578831999470241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F02AtanP3 * (q11EdgeS005G006082F02AtanDown ^ 2)) = q11EdgeS005G006082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02AtanDown ^ 2) 3 q11EdgeS005G006082F02AtanP3 q11EdgeS005G006082F02AtanP4 q11EdgeS005G006082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3a746205738a8c52 : q11EdgeS005G006082F02AtanP5 = N3.frac (429966775031305542832761674535970260069770263471954467676372833156786085375919197938843934531956081171981801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanP5_exact : (q11EdgeS005G006082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G006082F02AtanP5 = N3.frac (429966775031305542832761674535970260069770263471954467676372833156786085375919197938843934531956081171981801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a746205738a8c52
  have hBridge2 : q11EdgeS005G006082F02AtanP4 = N3.frac (127863891520262570855943367718351988187635017074101295603471731460932877578831999470241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ad1ea7d74962889
  have hBridge3 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge10 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127863891520262570855943367718351988187635017074101295603471731460932877578831999470241 : Int) * (3362691139141254553161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (429966775031305542832761674535970260069770263471954467676372833156786085375919197938843934531956081171981801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F02AtanP4 * (q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (429966775031305542832761674535970260069770263471954467676372833156786085375919197938843934531956081171981801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (429966775031305542832761674535970260069770263471954467676372833156786085375919197938843934531956081171981801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (429966775031305542832761674535970260069770263471954467676372833156786085375919197938843934531956081171981801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F02AtanP4 * (q11EdgeS005G006082F02AtanDown ^ 2)) = q11EdgeS005G006082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02AtanDown ^ 2) 4 q11EdgeS005G006082F02AtanP4 q11EdgeS005G006082F02AtanP5 q11EdgeS005G006082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_063c4324d869660a : q11EdgeS005G006082F02AtanP6 = N3.frac (1445845464522912361166435918100213426792326577850577022717457014503613629516902394433575425568997738671414531213186273493079022961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanP6_exact : (q11EdgeS005G006082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G006082F02AtanP6 = N3.frac (1445845464522912361166435918100213426792326577850577022717457014503613629516902394433575425568997738671414531213186273493079022961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_063c4324d869660a
  have hBridge2 : q11EdgeS005G006082F02AtanP5 = N3.frac (429966775031305542832761674535970260069770263471954467676372833156786085375919197938843934531956081171981801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a746205738a8c52
  have hBridge3 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57988715619 : Int) * (57988715619 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3362691139141254553161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082F02AtanDown ^ 2) = (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanDown) := pow_two q11EdgeS005G006082F02AtanDown
  have hBridge10 : (q11EdgeS005G006082F02AtanDown ^ 2) = N3.frac (3362691139141254553161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (429966775031305542832761674535970260069770263471954467676372833156786085375919197938843934531956081171981801 : Int) * (3362691139141254553161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1445845464522912361166435918100213426792326577850577022717457014503613629516902394433575425568997738671414531213186273493079022961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082F02AtanP5 * (q11EdgeS005G006082F02AtanDown ^ 2)) = N3.frac (1445845464522912361166435918100213426792326577850577022717457014503613629516902394433575425568997738671414531213186273493079022961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1445845464522912361166435918100213426792326577850577022717457014503613629516902394433575425568997738671414531213186273493079022961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1445845464522912361166435918100213426792326577850577022717457014503613629516902394433575425568997738671414531213186273493079022961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082F02AtanP5 * (q11EdgeS005G006082F02AtanDown ^ 2)) = q11EdgeS005G006082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082F02AtanDown ^ 2) 5 q11EdgeS005G006082F02AtanP5 q11EdgeS005G006082F02AtanP6 q11EdgeS005G006082F02AtanP5_exact hBridge19
def q11EdgeS005G006082F02AtanSeries : QI := ⟨((905197412334028097268424245003181593470050813560230749273386150291792258485795716664180651060922293228615844997416484830693667933285249729226419802647059037389 : Rat) / (5005 * 2 ^ 520)), ((905197412349652513321651318976137672037174729445849868066014327553325278040825100915216669618843949807804555117854989237423132019833531725179522599051293819699 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G006082F02AtanShifted : QI := ⟨((487682735276758285258986192977949198073371688782242306586411483714683499591021990866087462518778961358973935169061312997770377702523350184792084919816351136061146436311302461 : Rat) / (477313995361328125 * 2 ^ 520)), ((487682735278248345692143673814999615037960648417502077155741861382945052700100271683525555913137303064302125125912231238736300260836972057734904357448226802163740145455611587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G006082F02AtanPositive : QI := ⟨((2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G006082F02AtanValue : QI := ⟨((699908449283 : Rat) / 549755813888), ((174977112321 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_81a6f66613176aa6 : q11EdgeS005G006082F02AtanSeries.lo = N3.frac (905197412334028097268424245003181593470050813560230749273386150291792258485795716664180651060922293228615844997416484830693667933285249729226419802647059037389) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_639d9e35ae49d5e0 : q11EdgeS005G006082F02AtanSeries.hi = N3.frac (905197412349652513321651318976137672037174729445849868066014327553325278040825100915216669618843949807804555117854989237423132019833531725179522599051293819699) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanSeries_exact : atser q11EdgeS005G006082F02AtanRatio = q11EdgeS005G006082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082F02AtanRatio q11EdgeS005G006082F02AtanDown q11EdgeS005G006082F02AtanUp q11EdgeS005G006082F02AtanH0 q11EdgeS005G006082F02AtanP6 q11EdgeS005G006082F02AtanSeries
    q11EdgeS005G006082F02AtanDown_exact q11EdgeS005G006082F02AtanUp_exact q11EdgeS005G006082F02AtanH0_exact q11EdgeS005G006082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F02AtanDown = N3.frac (57988715619) (1099511627776) := by simp only [q11EdgeS005G006082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082F02AtanUp = N3.frac (14497178905) (274877906944) := by simp only [q11EdgeS005G006082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082F02AtanH0 = N3.frac (993245963093159514354411387675170137681113865189200551082994154870179762496979625026864479108169849349987231986979160920357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cfeecfa30115738
  have hBridge7 : q11EdgeS005G006082F02AtanP6 = N3.frac (1445845464522912361166435918100213426792326577850577022717457014503613629516902394433575425568997738671414531213186273493079022961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_063c4324d869660a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57988715619 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G006082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (57988715619 : Int) * (993245963093159514354411387675170137681113865189200551082994154870179762496979625026864479108169849349987231986979160920357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (57597057693528996682102110338030602661431188035614454386709830513806098110846312822120099514256228133506481596973914873489820380955983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanH0) = N3.frac (57597057693528996682102110338030602661431188035614454386709830513806098110846312822120099514256228133506481596973914873489820380955983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57988715619 : Int) * (1445845464522912361166435918100213426792326577850577022717457014503613629516902394433575425568997738671414531213186273493079022961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (83842721471240118421340271582500451149465701294352575245418317400906809209908077304588773938707511130670736134985657876464517227179800327859 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanP6) = N3.frac (83842721471240118421340271582500451149465701294352575245418317400906809209908077304588773938707511130670736134985657876464517227179800327859) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (83842721471240118421340271582500451149465701294352575245418317400906809209908077304588773938707511130670736134985657876464517227179800327859 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (83842721471240118421340271582500451149465701294352575245418317400906809209908077304588773938707511130670736134985657876464517227179800327859 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanP6) / (13 : Rat)) = N3.frac (83842721471240118421340271582500451149465701294352575245418317400906809209908077304588773938707511130670736134985657876464517227179800327859) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((57597057693528996682102110338030602661431188035614454386709830513806098110846312822120099514256228133506481596973914873489820380955983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (83842721471240118421340271582500451149465701294352575245418317400906809209908077304588773938707511130670736134985657876464517227179800327859 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (905197412334028097268424245003181593470050813560230749273386150291792258485795716664180651060922293228615844997416484830693667933285249729226419802647059037389 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanH0) - ((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanP6) / (13 : Rat))) = N3.frac (905197412334028097268424245003181593470050813560230749273386150291792258485795716664180651060922293228615844997416484830693667933285249729226419802647059037389) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((57597057693528996682102110338030602661431188035614454386709830513806098110846312822120099514256228133506481596973914873489820380955983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (83842721471240118421340271582500451149465701294352575245418317400906809209908077304588773938707511130670736134985657876464517227179800327859 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (905197412334028161827319777858072777902059932085578134361976146943275197457900115362423742690141817761971777802200055447160491872241814606904684731093311488819 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanH0) + ((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanP6) / (13 : Rat))) = N3.frac (905197412334028161827319777858072777902059932085578134361976146943275197457900115362423742690141817761971777802200055447160491872241814606904684731093311488819) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((14497178905 : Int) * 1099511627776 - (57988715619 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G006082F02AtanUp - q11EdgeS005G006082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((905197412334028161827319777858072777902059932085578134361976146943275197457900115362423742690141817761971777802200055447160491872241814606904684731093311488819 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (905197412349652513321651318976137672037174729445849868066014327553325278040825100915216669618843949807804555117854989237423132019833531725179522599051293819699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanH0) + ((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F02AtanUp - q11EdgeS005G006082F02AtanDown)) = N3.frac (905197412349652513321651318976137672037174729445849868066014327553325278040825100915216669618843949807804555117854989237423132019833531725179522599051293819699) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G006082F02AtanSeries.lo = N3.frac (905197412334028097268424245003181593470050813560230749273386150291792258485795716664180651060922293228615844997416484830693667933285249729226419802647059037389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81a6f66613176aa6
  have hBridge52 : q11EdgeS005G006082F02AtanSeries.hi = N3.frac (905197412349652513321651318976137672037174729445849868066014327553325278040825100915216669618843949807804555117854989237423132019833531725179522599051293819699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_639d9e35ae49d5e0
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (905197412334028097268424245003181593470050813560230749273386150291792258485795716664180651060922293228615844997416484830693667933285249729226419802647059037389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (905197412334028097268424245003181593470050813560230749273386150291792258485795716664180651060922293228615844997416484830693667933285249729226419802647059037389 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanH0) - ((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanP6) / (13 : Rat))) = q11EdgeS005G006082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (905197412349652513321651318976137672037174729445849868066014327553325278040825100915216669618843949807804555117854989237423132019833531725179522599051293819699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (905197412349652513321651318976137672037174729445849868066014327553325278040825100915216669618843949807804555117854989237423132019833531725179522599051293819699 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanH0) + ((q11EdgeS005G006082F02AtanDown * q11EdgeS005G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G006082F02AtanUp - q11EdgeS005G006082F02AtanDown)) = q11EdgeS005G006082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b55474ceb929a486 : q11EdgeS005G006082F02AtanShifted.lo = N3.frac (487682735276758285258986192977949198073371688782242306586411483714683499591021990866087462518778961358973935169061312997770377702523350184792084919816351136061146436311302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee37b790c4b8022d : q11EdgeS005G006082F02AtanShifted.hi = N3.frac (487682735278248345692143673814999615037960648417502077155741861382945052700100271683525555913137303064302125125912231238736300260836972057734904357448226802163740145455611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanShifted_exact : atanS q11EdgeS005G006082F02AtanReduced = q11EdgeS005G006082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082F02AtanReduced q11EdgeS005G006082F02AtanRatio q11EdgeS005G006082F02AtanIndex q11EdgeS005G006082F02AtanSeries q11EdgeS005G006082F02AtanShifted
    q11EdgeS005G006082F02AtanIndex_exact q11EdgeS005G006082F02AtanRatio_exact q11EdgeS005G006082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082F02AtanSeries.lo = N3.frac (905197412334028097268424245003181593470050813560230749273386150291792258485795716664180651060922293228615844997416484830693667933285249729226419802647059037389) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81a6f66613176aa6
  have hBridge9 : q11EdgeS005G006082F02AtanSeries.hi = N3.frac (905197412349652513321651318976137672037174729445849868066014327553325278040825100915216669618843949807804555117854989237423132019833531725179522599051293819699) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_639d9e35ae49d5e0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (905197412334028097268424245003181593470050813560230749273386150291792258485795716664180651060922293228615844997416484830693667933285249729226419802647059037389 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (487682735276758285258986192977949198073371688782242306586411483714683499591021990866087462518778961358973935169061312997770377702523350184792084919816351136061146436311302461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G006082F02AtanSeries.lo) = N3.frac (487682735276758285258986192977949198073371688782242306586411483714683499591021990866087462518778961358973935169061312997770377702523350184792084919816351136061146436311302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (905197412349652513321651318976137672037174729445849868066014327553325278040825100915216669618843949807804555117854989237423132019833531725179522599051293819699 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (487682735278248345692143673814999615037960648417502077155741861382945052700100271683525555913137303064302125125912231238736300260836972057734904357448226802163740145455611587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G006082F02AtanSeries.hi) = N3.frac (487682735278248345692143673814999615037960648417502077155741861382945052700100271683525555913137303064302125125912231238736300260836972057734904357448226802163740145455611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082F02AtanShifted.lo = N3.frac (487682735276758285258986192977949198073371688782242306586411483714683499591021990866087462518778961358973935169061312997770377702523350184792084919816351136061146436311302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b55474ceb929a486
  have hBridge21 : q11EdgeS005G006082F02AtanShifted.hi = N3.frac (487682735278248345692143673814999615037960648417502077155741861382945052700100271683525555913137303064302125125912231238736300260836972057734904357448226802163740145455611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee37b790c4b8022d
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (487682735276758285258986192977949198073371688782242306586411483714683499591021990866087462518778961358973935169061312997770377702523350184792084919816351136061146436311302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (487682735276758285258986192977949198073371688782242306586411483714683499591021990866087462518778961358973935169061312997770377702523350184792084919816351136061146436311302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G006082F02AtanSeries.lo) = q11EdgeS005G006082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (487682735278248345692143673814999615037960648417502077155741861382945052700100271683525555913137303064302125125912231238736300260836972057734904357448226802163740145455611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (487682735278248345692143673814999615037960648417502077155741861382945052700100271683525555913137303064302125125912231238736300260836972057734904357448226802163740145455611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G006082F02AtanSeries.hi) = q11EdgeS005G006082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_49df21a95d95ce7a : q11EdgeS005G006082F02AtanPositive.lo = N3.frac (2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fd0b3e432fd84cd : q11EdgeS005G006082F02AtanPositive.hi = N3.frac (2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082F02AtanPositive_exact : atanP q11EdgeS005G006082F02AtanMagnitude = q11EdgeS005G006082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082F02AtanMagnitude q11EdgeS005G006082F02AtanReduced q11EdgeS005G006082F02AtanShifted q11EdgeS005G006082F02AtanPositive
    q11EdgeS005G006082F02AtanReduced_exact q11EdgeS005G006082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F02AtanMagnitude = N3.frac (34670831238143492000021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 10636505815850000000000 < (34670831238143492000021 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G006082F02AtanShifted.lo = N3.frac (487682735276758285258986192977949198073371688782242306586411483714683499591021990866087462518778961358973935169061312997770377702523350184792084919816351136061146436311302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b55474ceb929a486
  have hBridge24 : q11EdgeS005G006082F02AtanShifted.hi = N3.frac (487682735278248345692143673814999615037960648417502077155741861382945052700100271683525555913137303064302125125912231238736300260836972057734904357448226802163740145455611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee37b790c4b8022d
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (487682735278248345692143673814999615037960648417502077155741861382945052700100271683525555913137303064302125125912231238736300260836972057734904357448226802163740145455611587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F02AtanShifted.hi) = N3.frac (2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (487682735276758285258986192977949198073371688782242306586411483714683499591021990866087462518778961358973935169061312997770377702523350184792084919816351136061146436311302461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F02AtanShifted.lo) = N3.frac (2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G006082F02AtanPositive.lo = N3.frac (2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49df21a95d95ce7a
  have hBridge46 : q11EdgeS005G006082F02AtanPositive.hi = N3.frac (2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fd0b3e432fd84cd
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G006082F02AtanShifted.hi) = q11EdgeS005G006082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G006082F02AtanShifted.lo) = q11EdgeS005G006082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G006082F02AtanValue_exact : atanI q11EdgeS005G006082F02AtanArgument = q11EdgeS005G006082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082F02AtanArgument q11EdgeS005G006082F02AtanMagnitude q11EdgeS005G006082F02AtanPositive q11EdgeS005G006082F02AtanValue
    q11EdgeS005G006082F02AtanMagnitude_exact q11EdgeS005G006082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F02AtanArgument = N3.frac (34670831238143492000021) (10636505815850000000000) := by simp only [q11EdgeS005G006082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (34670831238143492000021 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082F02AtanPositive.lo = N3.frac (2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49df21a95d95ce7a
  have hBridge10 : q11EdgeS005G006082F02AtanPositive.hi = N3.frac (2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fd0b3e432fd84cd
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1399816898566 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 916958429907472973257534734290270843555114171511446172730123793229741608926893092581882630134330671281239227381353902084509122936338650664233225936469790230328577462766665728 rfl
  have hInt13 : (2085803151217362424304852840392266880176420775352711984831789508247345742209311023050763993831294624878661966651627001473511390345799927431943292529064544769334584269227278653 : Int) * 1099511627776 < ((1399816898566 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 721373569344546032684066708971942532129315172533107754406263536502373356173646522137194051074784359372779558024489913455604113964876988558957702122012897769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G006082F02AtanPositive.lo) = N3.frac (1399816898566) 1099511627776 := root129_rdn_cert (1399816898566 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1399816898568 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 916965212007872782488243416729487519580850092216767688789273154045873524784246268507978048773360965964098256074383868269673385105303211325618410155889224579257458715938258943 rfl
  have hInt17 : (2085803151218852484746201981225577392170717742204282822279542032635830064954071240516862662051155664657585540014523494867747406831142768382586678151202498631553132618664001219 : Int) * 1099511627776 ≤ (1399816898568 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 721366787244146223453358026532725856103579251827786238347114175686241440316293346211098632435754064689920529331459947270439851795912427897572517902593463420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G006082F02AtanPositive.hi) = N3.frac (1399816898568) 1099511627776 := root129_rup_cert (1399816898568 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082F02AtanValue.lo = N3.frac (699908449283) (549755813888) := by simp only [q11EdgeS005G006082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082F02AtanValue.hi = N3.frac (174977112321) (137438953472) := by simp only [q11EdgeS005G006082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1399816898566 : Int) * 549755813888 = (699908449283 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082F02AtanPositive.lo) = q11EdgeS005G006082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1399816898568 : Int) * 137438953472 = (174977112321 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082F02AtanPositive.hi) = q11EdgeS005G006082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082F02 : EV := ⟨⟨((767195141601 : Rat) / 274877906944), ((3068780566411 : Rat) / 1099511627776)⟩, ⟨((2989070917695 : Rat) / 2199023255552), ((2989070917697 : Rat) / 2199023255552)⟩, ⟨((699908449283 : Rat) / 549755813888), ((174977112321 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G006082F02AtU_exact : edge q11EdgeS005G006082F02U q11EdgeS005G006082Y = q11EdgeS005G006082F02 := by
  refine q11Edge082_exact q11EdgeS005G006082F02U q11EdgeS005G006082Y q11EdgeS005G006082F02LogArgument q11EdgeS005G006082F02AtanArgument q11EdgeS005G006082F02LogValue q11EdgeS005G006082F02AtanValue q11EdgeS005G006082F02
    q11EdgeS005G006082F02LogArgument_exact q11EdgeS005G006082F02AtanArgument_exact q11EdgeS005G006082F02LogValue_exact q11EdgeS005G006082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082F02U = N3.frac (34670831238143492000021) (9314763485464078645000) := by simp only [q11EdgeS005G006082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (34670831238143492000021 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082F02LogValue.lo = N3.frac (2989070917695) (1099511627776) := by simp only [q11EdgeS005G006082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082F02LogValue.hi = N3.frac (2989070917697) (1099511627776) := by simp only [q11EdgeS005G006082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2989070917695 : Int) * (2199023255552 : Int) = (2989070917695 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.lo) = N3.frac (2989070917695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2989070917697 : Int) * (2199023255552 : Int) = (2989070917697 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.hi) = N3.frac (2989070917697) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082F02AtanValue.lo = N3.frac (699908449283) (549755813888) := by simp only [q11EdgeS005G006082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082F02AtanValue.hi = N3.frac (174977112321) (137438953472) := by simp only [q11EdgeS005G006082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2989070917695 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (790047662143 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.lo) - (1 : Rat)) = N3.frac (790047662143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (34670831238143492000021 : Int) * (790047662143 : Int) * (20483381524502112851480060887040000 : Int) = (27391609164249759942186814356905003 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.lo) - (1 : Rat))) = N3.frac (27391609164249759942186814356905003) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (699908449283 : Int) * (8001320908008637832609398784 : Int) = (11632156705251850410211796875 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082F02AtanValue.lo) = N3.frac (11632156705251850410211796875) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((27391609164249759942186814356905003 : Int) * 8001320908008637832609398784 + (11632156705251850410211796875 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (57169930329694496992329014356905003 : Int) * 20483381524502112851480060887040000 * 8001320908008637832609398784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F02AtanValue.lo)) = N3.frac (57169930329694496992329014356905003) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2989070917697 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (790047662145 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.hi) - (1 : Rat)) = N3.frac (790047662145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4096676304900422570296012177408000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (34670831238143492000021 : Int) * (790047662145 : Int) * (4096676304900422570296012177408000 : Int) = (5478321832863820320932620268181009 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.hi) - (1 : Rat))) = N3.frac (5478321832863820320932620268181009) (4096676304900422570296012177408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2000330227002159458152349696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (174977112321 : Int) * (2000330227002159458152349696 : Int) = (2908039176317117487637265625 : Int) * 1862952697092815729 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082F02AtanValue.hi) = N3.frac (2908039176317117487637265625) (2000330227002159458152349696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4096676304900422570296012177408000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2000330227002159458152349696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4096676304900422570296012177408000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5478321832863820320932620268181009 : Int) * 2000330227002159458152349696 + (2908039176317117487637265625 : Int) * 4096676304900422570296012177408000) * (4096676304900422570296012177408000 : Int) = (11433986065961276935613740268181009 : Int) * 4096676304900422570296012177408000 * 2000330227002159458152349696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F02AtanValue.hi)) = N3.frac (11433986065961276935613740268181009) (4096676304900422570296012177408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt79 : (3068780566404 : Int) * 20483381524502112851480060887040000 ≤ (57169930329694496992329014356905003 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (57169930329694496992329014356905003 : Int) * 1099511627776 < ((3068780566404 : Int)+1) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F02AtanValue.lo))) = N3.frac (3068780566404) 1099511627776 := root129_rdn_cert (3068780566404 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4096676304900422570296012177408000 : Nat) := by decide +kernel
  have hInt83 : ((3068780566411 : Int)-1) * 4096676304900422570296012177408000 < (11433986065961276935613740268181009 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (11433986065961276935613740268181009 : Int) * 1099511627776 ≤ (3068780566411 : Int) * 4096676304900422570296012177408000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F02AtanValue.hi))) = N3.frac (3068780566411) 1099511627776 := root129_rup_cert (3068780566411 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082F02.g.lo = N3.frac (767195141601) (274877906944) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3068780566404 : Int) * 274877906944 = (767195141601 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F02AtanValue.lo))) = q11EdgeS005G006082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082F02.g.hi = N3.frac (3068780566411) (1099511627776) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3068780566411 : Int) * 1099511627776 = (3068780566411 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082F02AtanValue.hi))) = q11EdgeS005G006082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082F02.l.lo = N3.frac (2989070917695) (2199023255552) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2989070917695 : Int) * 2199023255552 = (2989070917695 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.lo) = q11EdgeS005G006082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082F02.l.hi = N3.frac (2989070917697) (2199023255552) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2989070917697 : Int) * 2199023255552 = (2989070917697 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082F02LogValue.hi) = q11EdgeS005G006082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082F02.a.lo = N3.frac (699908449283) (549755813888) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (699908449283 : Int) * 549755813888 = (699908449283 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082F02AtanValue.lo = q11EdgeS005G006082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082F02.a.hi = N3.frac (174977112321) (137438953472) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (174977112321 : Int) * 137438953472 = (174977112321 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082F02AtanValue.hi = q11EdgeS005G006082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082F02_exact : edge (q11EdgeS005G006082X + frequencyEdge 2) q11EdgeS005G006082Y = q11EdgeS005G006082F02 := by
  rw [q11EdgeS005G006082F02U_exact]
  exact q11EdgeS005G006082F02AtU_exact

end Li2Lean.P0.Q11Data
end
