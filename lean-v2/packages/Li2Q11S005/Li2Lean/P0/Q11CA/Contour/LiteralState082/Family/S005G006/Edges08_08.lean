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

def q11EdgeS005G006082P08U : Rat := ((-259531832346802918729 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082P08LogArgument : Rat := ((113202612742612163129024141227494953378975441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082P08AtanArgument : Rat := ((-259531832346802918729 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082P08U_exact : q11EdgeS005G006082X - pinnedEdge 8 = q11EdgeS005G006082P08U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 32 - (40 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (-259531832346802918729 : Int) * 9314763485464078645000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - pinnedEdge 8) = N3.frac (-259531832346802918729) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082P08U = N3.frac (-259531832346802918729) (9314763485464078645000) := by simp only [q11EdgeS005G006082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-259531832346802918729 : Int) * 9314763485464078645000 = (-259531832346802918729 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - pinnedEdge 8) = q11EdgeS005G006082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082P08LogArgument_exact : q11EdgeS005G006082P08U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082P08LogArgument := by
  have hBridge1 : q11EdgeS005G006082P08U = N3.frac (-259531832346802918729) (9314763485464078645000) := by simp only [q11EdgeS005G006082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-259531832346802918729 : Int) * (-259531832346802918729 : Int) * (86764818790134910858443924638745036025000000 : Int) = (67356772001289017801641227494953378975441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P08U * q11EdgeS005G006082P08U) = N3.frac (67356772001289017801641227494953378975441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08U ^ 2) = (q11EdgeS005G006082P08U * q11EdgeS005G006082P08U) := pow_two q11EdgeS005G006082P08U
  have hBridge8 : (q11EdgeS005G006082P08U ^ 2) = N3.frac (67356772001289017801641227494953378975441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67356772001289017801641227494953378975441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (113202612742612163129024141227494953378975441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082P08U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (113202612742612163129024141227494953378975441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082P08LogArgument = N3.frac (113202612742612163129024141227494953378975441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (113202612742612163129024141227494953378975441 : Int) * 86764818790134910858443924638745036025000000 = (113202612742612163129024141227494953378975441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082P08U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082P08AtanArgument_exact : q11EdgeS005G006082P08U / q11EdgeS005G006082Y = q11EdgeS005G006082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G006082P08U = N3.frac (-259531832346802918729) (9314763485464078645000) := by simp only [q11EdgeS005G006082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-259531832346802918729 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (-259531832346802918729 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P08U / q11EdgeS005G006082Y) = N3.frac (-259531832346802918729) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082P08AtanArgument = N3.frac (-259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-259531832346802918729 : Int) * 10636505815850000000000 = (-259531832346802918729 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P08U / q11EdgeS005G006082Y) = q11EdgeS005G006082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082P08LogK : Int := 0
def q11EdgeS005G006082P08LogDown : Rat := ((717269918503 : Rat) / 549755813888)
def q11EdgeS005G006082P08LogUp : Rat := ((1434539837007 : Rat) / 1099511627776)
def q11EdgeS005G006082P08LogY : Rat := ((167514104615 : Rat) / 1267025732391)
theorem q11EdgeS005G006082P08LogK_exact : logRed q11EdgeS005G006082P08LogArgument = q11EdgeS005G006082P08LogK := by
  have hBridge1 : q11EdgeS005G006082P08LogArgument = N3.frac (113202612742612163129024141227494953378975441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-10195826171714795625747125161220095796405839 : Int) * 113202612742612163129024141227494953378975441 + (13302559468249023152578956720401201706427362 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082P08LogArgument.num = (113202612742612163129024141227494953378975441 : Int) ∧ q11EdgeS005G006082P08LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (-10195826171714795625747125161220095796405839) (13302559468249023152578956720401201706427362) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 113202612742612163129024141227494953378975441 := by decide +kernel
  have hInt6 : (113202612742612163129024141227494953378975441 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 113202612742612163129024141227494953378975441 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (113202612742612163129024141227494953378975441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (113202612742612163129024141227494953378975441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P08LogArgument / pow2z (1 : Int)) = N3.frac (113202612742612163129024141227494953378975441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (113202612742612163129024141227494953378975441 : Int) * 3 ≤ (4 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (173529637580269821716887849277490072050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (113202612742612163129024141227494953378975441 : Int) * 3 < (2 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G006082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 113202612742612163129024141227494953378975441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G006082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G006082P08LogDown_exact : rdn (q11EdgeS005G006082P08LogArgument / pow2z q11EdgeS005G006082P08LogK) = q11EdgeS005G006082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P08LogArgument = N3.frac (113202612742612163129024141227494953378975441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (113202612742612163129024141227494953378975441 : Int) * 1 * (86764818790134910858443924638745036025000000 : Int) = (113202612742612163129024141227494953378975441 : Int) * 86764818790134910858443924638745036025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P08LogArgument / pow2z q11EdgeS005G006082P08LogK) = N3.frac (113202612742612163129024141227494953378975441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (86764818790134910858443924638745036025000000 : Nat) := by decide +kernel
  have hInt17 : (1434539837006 : Int) * 86764818790134910858443924638745036025000000 ≤ (113202612742612163129024141227494953378975441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (113202612742612163129024141227494953378975441 : Int) * 1099511627776 < ((1434539837006 : Int)+1) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082P08LogArgument / pow2z q11EdgeS005G006082P08LogK)) = N3.frac (1434539837006) 1099511627776 := root129_rdn_cert (1434539837006 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P08LogDown = N3.frac (717269918503) (549755813888) := by simp only [q11EdgeS005G006082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1434539837006 : Int) * 549755813888 = (717269918503 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082P08LogArgument / pow2z q11EdgeS005G006082P08LogK)) = q11EdgeS005G006082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P08LogUp_exact : rup (q11EdgeS005G006082P08LogArgument / pow2z q11EdgeS005G006082P08LogK) = q11EdgeS005G006082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P08LogArgument = N3.frac (113202612742612163129024141227494953378975441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (113202612742612163129024141227494953378975441 : Int) * 1 * (86764818790134910858443924638745036025000000 : Int) = (113202612742612163129024141227494953378975441 : Int) * 86764818790134910858443924638745036025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P08LogArgument / pow2z q11EdgeS005G006082P08LogK) = N3.frac (113202612742612163129024141227494953378975441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (86764818790134910858443924638745036025000000 : Nat) := by decide +kernel
  have hInt17 : ((1434539837007 : Int)-1) * 86764818790134910858443924638745036025000000 < (113202612742612163129024141227494953378975441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (113202612742612163129024141227494953378975441 : Int) * 1099511627776 ≤ (1434539837007 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082P08LogArgument / pow2z q11EdgeS005G006082P08LogK)) = N3.frac (1434539837007) 1099511627776 := root129_rup_cert (1434539837007 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P08LogUp = N3.frac (1434539837007) (1099511627776) := by simp only [q11EdgeS005G006082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1434539837007 : Int) * 1099511627776 = (1434539837007 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082P08LogArgument / pow2z q11EdgeS005G006082P08LogK)) = q11EdgeS005G006082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P08LogY_exact : logCoordinate q11EdgeS005G006082P08LogDown = q11EdgeS005G006082P08LogY := by
  have hBridge1 : q11EdgeS005G006082P08LogDown = N3.frac (717269918503) (549755813888) := by simp only [q11EdgeS005G006082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((717269918503 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (167514104615 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082P08LogDown - (1 : Rat)) = N3.frac (167514104615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((717269918503 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1267025732391 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P08LogDown + (1 : Rat)) = N3.frac (1267025732391) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (167514104615 : Int) * 549755813888 * (1267025732391 : Int) = (167514104615 : Int) * 549755813888 * (1267025732391 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082P08LogDown - (1 : Rat)) / (q11EdgeS005G006082P08LogDown + (1 : Rat))) = N3.frac (167514104615) (1267025732391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082P08LogDown = ((q11EdgeS005G006082P08LogDown - (1 : Rat)) / (q11EdgeS005G006082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082P08LogDown = N3.frac (167514104615) (1267025732391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (167514104615 : Int) * 1267025732391 = (167514104615 : Int) * 1267025732391 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082P08LogDown = q11EdgeS005G006082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082P08LogH0 : Rat := ((25025395250710223951430160639289285048215231169927896022895209222257180651365301003103160883052459488194146060721385124444 : Rat) / 24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269)
def q11EdgeS005G006082P08LogH1 : Rat := ((5220680600306733988086294263363870792435892010359469198191386584922470342240089834351880406476463 : Rat) / 15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149)
def q11EdgeS005G006082P08LogH2 : Rat := ((9775793684147275823424747727623627408712701140745171328356689173039441504 : Rat) / 48268010745024454409941836474648855120019915123131708126089269980720068145)
def q11EdgeS005G006082P08LogH3 : Rat := ((870900131415134167926167972404936480654697146487 : Rat) / 6013378299737020287221928310957172285169168605709)
def q11EdgeS005G006082P08LogH4 : Rat := ((60307895788401130946228 : Rat) / 535118068846983315525627)
def q11EdgeS005G006082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P08LogP1 : Rat := ((28060975244965164298225 : Rat) / 1605354206540949946576881)
def q11EdgeS005G006082P08LogP2 : Rat := ((787418331698547762494700258406368156738150625 : Rat) / 2577162128458722980237969276124502407929643688161)
def q11EdgeS005G006082P08LogP3 : Rat := ((22095726313224717295638704755781341088365664957337291453062470140625 : Rat) / 4137258063859238949423585983541330438858849867697003553664794569776005841)
def q11EdgeS005G006082P08LogP4 : Rat := ((620027629094924188022691524125574428486510608870541856353132684071484653207861345187890625 : Rat) / 6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921)
def q11EdgeS005G006082P08LogP5 : Rat := ((17398579951227110297677061264578871800297738283504830292680614360239764044793887514549160346986062435846181640625 : Rat) / 10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401)
def q11EdgeS005G006082P08LogP6 : Rat := ((488221121308931157693511155490071207356712143653916705313785649584231723278425253835317758225511777848879841654254943674719707275390625 : Rat) / 17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281)
theorem q11EdgeS005G006082P08LogH6_exact : hsum (q11EdgeS005G006082P08LogY ^ 2) 6 0 = q11EdgeS005G006082P08LogH6 := by
  have hBridge1 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge8 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082P08LogH5_exact : hsum (q11EdgeS005G006082P08LogY ^ 2) 5 1 = q11EdgeS005G006082P08LogH5 := by
  have hBridge1 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge8 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28060975244965164298225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1605354206540949946576881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH6)) = q11EdgeS005G006082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 5 0 q11EdgeS005G006082P08LogH6 q11EdgeS005G006082P08LogH5 q11EdgeS005G006082P08LogH6_exact hBridge32
theorem q11EdgeS005G006082P08LogH4_exact : hsum (q11EdgeS005G006082P08LogY ^ 2) 4 2 = q11EdgeS005G006082P08LogH4 := by
  have hBridge1 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge8 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P08LogH4 = N3.frac (60307895788401130946228) (535118068846983315525627) := by simp only [q11EdgeS005G006082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28060975244965164298225 : Int) * (1 : Int) * (1605354206540949946576881 : Int) = (2550997749542287663475 : Int) * 1605354206540949946576881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH5) = N3.frac (2550997749542287663475) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (535118068846983315525627 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1605354206540949946576881 + (2550997749542287663475 : Int) * 9) * (535118068846983315525627 : Int) = (60307895788401130946228 : Int) * 9 * 1605354206540949946576881 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH5)) = N3.frac (60307895788401130946228) (535118068846983315525627) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (535118068846983315525627 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (535118068846983315525627 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60307895788401130946228 : Int) * 535118068846983315525627 = (60307895788401130946228 : Int) * 535118068846983315525627 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH5)) = q11EdgeS005G006082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 4 1 q11EdgeS005G006082P08LogH5 q11EdgeS005G006082P08LogH4 q11EdgeS005G006082P08LogH5_exact hBridge32
theorem q11EdgeS005G006082P08LogH3_exact : hsum (q11EdgeS005G006082P08LogY ^ 2) 3 3 = q11EdgeS005G006082P08LogH3 := by
  have hBridge1 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge8 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P08LogH3 = N3.frac (870900131415134167926167972404936480654697146487) (6013378299737020287221928310957172285169168605709) := by simp only [q11EdgeS005G006082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P08LogH4 = N3.frac (60307895788401130946228) (535118068846983315525627) := by simp only [q11EdgeS005G006082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (535118068846983315525627 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (859054042819574326745989758708167469309881229387 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28060975244965164298225 : Int) * (60307895788401130946228 : Int) * (859054042819574326745989758708167469309881229387 : Int) = (1692298370794263025739744813824144477830845300 : Int) * 1605354206540949946576881 * 535118068846983315525627 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH4) = N3.frac (1692298370794263025739744813824144477830845300) (859054042819574326745989758708167469309881229387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (859054042819574326745989758708167469309881229387 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6013378299737020287221928310957172285169168605709 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 859054042819574326745989758708167469309881229387 + (1692298370794263025739744813824144477830845300 : Int) * 7) * (6013378299737020287221928310957172285169168605709 : Int) = (870900131415134167926167972404936480654697146487 : Int) * 7 * 859054042819574326745989758708167469309881229387 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH4)) = N3.frac (870900131415134167926167972404936480654697146487) (6013378299737020287221928310957172285169168605709) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6013378299737020287221928310957172285169168605709 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6013378299737020287221928310957172285169168605709 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (870900131415134167926167972404936480654697146487 : Int) * 6013378299737020287221928310957172285169168605709 = (870900131415134167926167972404936480654697146487 : Int) * 6013378299737020287221928310957172285169168605709 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH4)) = q11EdgeS005G006082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 3 2 q11EdgeS005G006082P08LogH4 q11EdgeS005G006082P08LogH3 q11EdgeS005G006082P08LogH4_exact hBridge32
theorem q11EdgeS005G006082P08LogH2_exact : hsum (q11EdgeS005G006082P08LogY ^ 2) 2 4 = q11EdgeS005G006082P08LogH2 := by
  have hBridge1 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge8 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P08LogH2 = N3.frac (9775793684147275823424747727623627408712701140745171328356689173039441504) (48268010745024454409941836474648855120019915123131708126089269980720068145) := by simp only [q11EdgeS005G006082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P08LogH3 = N3.frac (870900131415134167926167972404936480654697146487) (6013378299737020287221928310957172285169168605709) := by simp only [q11EdgeS005G006082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6013378299737020287221928310957172285169168605709 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9653602149004890881988367294929771024003983024626341625217853996144013629 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28060975244965164298225 : Int) * (870900131415134167926167972404936480654697146487 : Int) * (9653602149004890881988367294929771024003983024626341625217853996144013629 : Int) = (24438307028476988287276086538771276941743623223765940627767035379085575 : Int) * 1605354206540949946576881 * 6013378299737020287221928310957172285169168605709 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH3) = N3.frac (24438307028476988287276086538771276941743623223765940627767035379085575) (9653602149004890881988367294929771024003983024626341625217853996144013629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9653602149004890881988367294929771024003983024626341625217853996144013629 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (48268010745024454409941836474648855120019915123131708126089269980720068145 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9653602149004890881988367294929771024003983024626341625217853996144013629 + (24438307028476988287276086538771276941743623223765940627767035379085575 : Int) * 5) * (48268010745024454409941836474648855120019915123131708126089269980720068145 : Int) = (9775793684147275823424747727623627408712701140745171328356689173039441504 : Int) * 5 * 9653602149004890881988367294929771024003983024626341625217853996144013629 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH3)) = N3.frac (9775793684147275823424747727623627408712701140745171328356689173039441504) (48268010745024454409941836474648855120019915123131708126089269980720068145) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48268010745024454409941836474648855120019915123131708126089269980720068145 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48268010745024454409941836474648855120019915123131708126089269980720068145 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9775793684147275823424747727623627408712701140745171328356689173039441504 : Int) * 48268010745024454409941836474648855120019915123131708126089269980720068145 = (9775793684147275823424747727623627408712701140745171328356689173039441504 : Int) * 48268010745024454409941836474648855120019915123131708126089269980720068145 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH3)) = q11EdgeS005G006082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 2 3 q11EdgeS005G006082P08LogH3 q11EdgeS005G006082P08LogH2 q11EdgeS005G006082P08LogH3_exact hBridge32
theorem q11EdgeS005G006082P08LogH1_exact : hsum (q11EdgeS005G006082P08LogY ^ 2) 1 5 = q11EdgeS005G006082P08LogH1 := by
  have hBridge1 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge8 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P08LogH1 = N3.frac (5220680600306733988086294263363870792435892010359469198191386584922470342240089834351880406476463) (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149) := by simp only [q11EdgeS005G006082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P08LogH2 = N3.frac (9775793684147275823424747727623627408712701140745171328356689173039441504) (48268010745024454409941836474648855120019915123131708126089269980720068145) := by simp only [q11EdgeS005G006082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (48268010745024454409941836474648855120019915123131708126089269980720068145 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28060975244965164298225 : Int) * (9775793684147275823424747727623627408712701140745171328356689173039441504 : Int) * (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 : Int) = (54863660914148701836382790811890623864399299682735976360941424065030675045502239025090819706080 : Int) * 1605354206540949946576881 * 48268010745024454409941836474648855120019915123131708126089269980720068145 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH2) = N3.frac (54863660914148701836382790811890623864399299682735976360941424065030675045502239025090819706080) (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 + (54863660914148701836382790811890623864399299682735976360941424065030675045502239025090819706080 : Int) * 3) * (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 : Int) = (5220680600306733988086294263363870792435892010359469198191386584922470342240089834351880406476463 : Int) * 3 * 15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH2)) = N3.frac (5220680600306733988086294263363870792435892010359469198191386584922470342240089834351880406476463) (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5220680600306733988086294263363870792435892010359469198191386584922470342240089834351880406476463 : Int) * 15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 = (5220680600306733988086294263363870792435892010359469198191386584922470342240089834351880406476463 : Int) * 15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH2)) = q11EdgeS005G006082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 1 4 q11EdgeS005G006082P08LogH2 q11EdgeS005G006082P08LogH1 q11EdgeS005G006082P08LogH2_exact hBridge32
theorem q11EdgeS005G006082P08LogH0_exact : hsum (q11EdgeS005G006082P08LogY ^ 2) 0 6 = q11EdgeS005G006082P08LogH0 := by
  have hBridge1 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge8 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P08LogH0 = N3.frac (25025395250710223951430160639289285048215231169927896022895209222257180651365301003103160883052459488194146060721385124444) (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269) := by simp only [q11EdgeS005G006082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P08LogH1 = N3.frac (5220680600306733988086294263363870792435892010359469198191386584922470342240089834351880406476463) (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149) := by simp only [q11EdgeS005G006082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28060975244965164298225 : Int) * (5220680600306733988086294263363870792435892010359469198191386584922470342240089834351880406476463 : Int) * (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 : Int) = (146497389087077135774034814889305858183998661840955419061909510052199037005399743799985708750417874661907955156375178175 : Int) * 1605354206540949946576881 * 15497450818177755858749734417655940505714478132030199665491335482572319001583762785980368760311149 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH1) = N3.frac (146497389087077135774034814889305858183998661840955419061909510052199037005399743799985708750417874661907955156375178175) (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 + (146497389087077135774034814889305858183998661840955419061909510052199037005399743799985708750417874661907955156375178175 : Int) * 1) * (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 : Int) = (25025395250710223951430160639289285048215231169927896022895209222257180651365301003103160883052459488194146060721385124444 : Int) * 1 * 24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH1)) = N3.frac (25025395250710223951430160639289285048215231169927896022895209222257180651365301003103160883052459488194146060721385124444) (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25025395250710223951430160639289285048215231169927896022895209222257180651365301003103160883052459488194146060721385124444 : Int) * 24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 = (25025395250710223951430160639289285048215231169927896022895209222257180651365301003103160883052459488194146060721385124444 : Int) * 24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P08LogY ^ 2) * q11EdgeS005G006082P08LogH1)) = q11EdgeS005G006082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 0 5 q11EdgeS005G006082P08LogH1 q11EdgeS005G006082P08LogH0 q11EdgeS005G006082P08LogH1_exact hBridge32
theorem q11EdgeS005G006082P08LogP0_exact : (q11EdgeS005G006082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P08LogP0 := by
  have hBridge1 : q11EdgeS005G006082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082P08LogP1_exact : (q11EdgeS005G006082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P08LogP1 := by
  have hBridge1 : q11EdgeS005G006082P08LogP1 = N3.frac (28060975244965164298225) (1605354206540949946576881) := by simp only [q11EdgeS005G006082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge10 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28060975244965164298225 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1 * 1605354206540949946576881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P08LogP0 * (q11EdgeS005G006082P08LogY ^ 2)) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28060975244965164298225 : Int) * 1605354206540949946576881 = (28060975244965164298225 : Int) * 1605354206540949946576881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P08LogP0 * (q11EdgeS005G006082P08LogY ^ 2)) = q11EdgeS005G006082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 0 q11EdgeS005G006082P08LogP0 q11EdgeS005G006082P08LogP1 q11EdgeS005G006082P08LogP0_exact hBridge19
theorem q11EdgeS005G006082P08LogP2_exact : (q11EdgeS005G006082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P08LogP2 := by
  have hBridge1 : q11EdgeS005G006082P08LogP2 = N3.frac (787418331698547762494700258406368156738150625) (2577162128458722980237969276124502407929643688161) := by simp only [q11EdgeS005G006082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P08LogP1 = N3.frac (28060975244965164298225) (1605354206540949946576881) := by simp only [q11EdgeS005G006082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge10 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge9.trans hBridge8
  have hInt11 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2577162128458722980237969276124502407929643688161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28060975244965164298225 : Int) * (28060975244965164298225 : Int) * (2577162128458722980237969276124502407929643688161 : Int) = (787418331698547762494700258406368156738150625 : Int) * 1605354206540949946576881 * 1605354206540949946576881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P08LogP1 * (q11EdgeS005G006082P08LogY ^ 2)) = N3.frac (787418331698547762494700258406368156738150625) (2577162128458722980237969276124502407929643688161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2577162128458722980237969276124502407929643688161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2577162128458722980237969276124502407929643688161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (787418331698547762494700258406368156738150625 : Int) * 2577162128458722980237969276124502407929643688161 = (787418331698547762494700258406368156738150625 : Int) * 2577162128458722980237969276124502407929643688161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P08LogP1 * (q11EdgeS005G006082P08LogY ^ 2)) = q11EdgeS005G006082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 1 q11EdgeS005G006082P08LogP1 q11EdgeS005G006082P08LogP2 q11EdgeS005G006082P08LogP1_exact hBridge19
theorem q11EdgeS005G006082P08LogP3_exact : (q11EdgeS005G006082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P08LogP3 := by
  have hBridge1 : q11EdgeS005G006082P08LogP3 = N3.frac (22095726313224717295638704755781341088365664957337291453062470140625) (4137258063859238949423585983541330438858849867697003553664794569776005841) := by simp only [q11EdgeS005G006082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P08LogP2 = N3.frac (787418331698547762494700258406368156738150625) (2577162128458722980237969276124502407929643688161) := by simp only [q11EdgeS005G006082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge10 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge9.trans hBridge8
  have hInt11 : (2577162128458722980237969276124502407929643688161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4137258063859238949423585983541330438858849867697003553664794569776005841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (787418331698547762494700258406368156738150625 : Int) * (28060975244965164298225 : Int) * (4137258063859238949423585983541330438858849867697003553664794569776005841 : Int) = (22095726313224717295638704755781341088365664957337291453062470140625 : Int) * 2577162128458722980237969276124502407929643688161 * 1605354206540949946576881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P08LogP2 * (q11EdgeS005G006082P08LogY ^ 2)) = N3.frac (22095726313224717295638704755781341088365664957337291453062470140625) (4137258063859238949423585983541330438858849867697003553664794569776005841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4137258063859238949423585983541330438858849867697003553664794569776005841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4137258063859238949423585983541330438858849867697003553664794569776005841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22095726313224717295638704755781341088365664957337291453062470140625 : Int) * 4137258063859238949423585983541330438858849867697003553664794569776005841 = (22095726313224717295638704755781341088365664957337291453062470140625 : Int) * 4137258063859238949423585983541330438858849867697003553664794569776005841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P08LogP2 * (q11EdgeS005G006082P08LogY ^ 2)) = q11EdgeS005G006082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 2 q11EdgeS005G006082P08LogP2 q11EdgeS005G006082P08LogP3 q11EdgeS005G006082P08LogP2_exact hBridge19
theorem q11EdgeS005G006082P08LogP4_exact : (q11EdgeS005G006082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P08LogP4 := by
  have hBridge1 : q11EdgeS005G006082P08LogP4 = N3.frac (620027629094924188022691524125574428486510608870541856353132684071484653207861345187890625) (6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921) := by simp only [q11EdgeS005G006082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P08LogP3 = N3.frac (22095726313224717295638704755781341088365664957337291453062470140625) (4137258063859238949423585983541330438858849867697003553664794569776005841) := by simp only [q11EdgeS005G006082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge10 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge9.trans hBridge8
  have hInt11 : (4137258063859238949423585983541330438858849867697003553664794569776005841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22095726313224717295638704755781341088365664957337291453062470140625 : Int) * (28060975244965164298225 : Int) * (6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921 : Int) = (620027629094924188022691524125574428486510608870541856353132684071484653207861345187890625 : Int) * 4137258063859238949423585983541330438858849867697003553664794569776005841 * 1605354206540949946576881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P08LogP3 * (q11EdgeS005G006082P08LogY ^ 2)) = N3.frac (620027629094924188022691524125574428486510608870541856353132684071484653207861345187890625) (6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (620027629094924188022691524125574428486510608870541856353132684071484653207861345187890625 : Int) * 6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921 = (620027629094924188022691524125574428486510608870541856353132684071484653207861345187890625 : Int) * 6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P08LogP3 * (q11EdgeS005G006082P08LogY ^ 2)) = q11EdgeS005G006082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 3 q11EdgeS005G006082P08LogP3 q11EdgeS005G006082P08LogP4 q11EdgeS005G006082P08LogP3_exact hBridge19
theorem q11EdgeS005G006082P08LogP5_exact : (q11EdgeS005G006082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P08LogP5 := by
  have hBridge1 : q11EdgeS005G006082P08LogP5 = N3.frac (17398579951227110297677061264578871800297738283504830292680614360239764044793887514549160346986062435846181640625) (10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401) := by simp only [q11EdgeS005G006082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P08LogP4 = N3.frac (620027629094924188022691524125574428486510608870541856353132684071484653207861345187890625) (6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921) := by simp only [q11EdgeS005G006082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge10 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge9.trans hBridge8
  have hInt11 : (6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (620027629094924188022691524125574428486510608870541856353132684071484653207861345187890625 : Int) * (28060975244965164298225 : Int) * (10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401 : Int) = (17398579951227110297677061264578871800297738283504830292680614360239764044793887514549160346986062435846181640625 : Int) * 6641764636361895368035600464709688788163347770870085570924858063959565286393041193991586611561921 * 1605354206540949946576881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P08LogP4 * (q11EdgeS005G006082P08LogY ^ 2)) = N3.frac (17398579951227110297677061264578871800297738283504830292680614360239764044793887514549160346986062435846181640625) (10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17398579951227110297677061264578871800297738283504830292680614360239764044793887514549160346986062435846181640625 : Int) * 10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401 = (17398579951227110297677061264578871800297738283504830292680614360239764044793887514549160346986062435846181640625 : Int) * 10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P08LogP4 * (q11EdgeS005G006082P08LogY ^ 2)) = q11EdgeS005G006082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 4 q11EdgeS005G006082P08LogP4 q11EdgeS005G006082P08LogP5 q11EdgeS005G006082P08LogP4_exact hBridge19
theorem q11EdgeS005G006082P08LogP6_exact : (q11EdgeS005G006082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P08LogP6 := by
  have hBridge1 : q11EdgeS005G006082P08LogP6 = N3.frac (488221121308931157693511155490071207356712143653916705313785649584231723278425253835317758225511777848879841654254943674719707275390625) (17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281) := by simp only [q11EdgeS005G006082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P08LogP5 = N3.frac (17398579951227110297677061264578871800297738283504830292680614360239764044793887514549160346986062435846181640625) (10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401) := by simp only [q11EdgeS005G006082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge10 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge9.trans hBridge8
  have hInt11 : (10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17398579951227110297677061264578871800297738283504830292680614360239764044793887514549160346986062435846181640625 : Int) * (28060975244965164298225 : Int) * (17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281 : Int) = (488221121308931157693511155490071207356712143653916705313785649584231723278425253835317758225511777848879841654254943674719707275390625 : Int) * 10662384797838491492424053924742848224299099646322974544499985590944992120439957682558503646129446405799530616670718548401 * 1605354206540949946576881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P08LogP5 * (q11EdgeS005G006082P08LogY ^ 2)) = N3.frac (488221121308931157693511155490071207356712143653916705313785649584231723278425253835317758225511777848879841654254943674719707275390625) (17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (488221121308931157693511155490071207356712143653916705313785649584231723278425253835317758225511777848879841654254943674719707275390625 : Int) * 17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281 = (488221121308931157693511155490071207356712143653916705313785649584231723278425253835317758225511777848879841654254943674719707275390625 : Int) * 17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P08LogP5 * (q11EdgeS005G006082P08LogY ^ 2)) = q11EdgeS005G006082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08LogY ^ 2) 5 q11EdgeS005G006082P08LogP5 q11EdgeS005G006082P08LogP6 q11EdgeS005G006082P08LogP5_exact hBridge19
def q11EdgeS005G006082P08LogPositive : QI := ⟨((146222962989 : Rat) / 549755813888), ((73111481499 : Rat) / 274877906944)⟩
theorem q11EdgeS005G006082P08LogPositive_exact : logPos q11EdgeS005G006082P08LogArgument q11EdgeS005G006082P08LogK = q11EdgeS005G006082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082P08LogArgument q11EdgeS005G006082P08LogK q11EdgeS005G006082P08LogDown q11EdgeS005G006082P08LogUp q11EdgeS005G006082P08LogY q11EdgeS005G006082P08LogH0 q11EdgeS005G006082P08LogP6 q11EdgeS005G006082P08LogPositive
    q11EdgeS005G006082P08LogDown_exact q11EdgeS005G006082P08LogUp_exact q11EdgeS005G006082P08LogY_exact q11EdgeS005G006082P08LogH0_exact q11EdgeS005G006082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P08LogDown = N3.frac (717269918503) (549755813888) := by simp only [q11EdgeS005G006082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P08LogUp = N3.frac (1434539837007) (1099511627776) := by simp only [q11EdgeS005G006082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P08LogY = N3.frac (167514104615) (1267025732391) := by simp only [q11EdgeS005G006082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082P08LogH0 = N3.frac (25025395250710223951430160639289285048215231169927896022895209222257180651365301003103160883052459488194146060721385124444) (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269) := by simp only [q11EdgeS005G006082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P08LogP6 = N3.frac (488221121308931157693511155490071207356712143653916705313785649584231723278425253835317758225511777848879841654254943674719707275390625) (17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281) := by simp only [q11EdgeS005G006082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (717269918503 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1267025732391 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1267025732391 ≤ (167514104615 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G006082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (167514104615 : Int) * (25025395250710223951430160639289285048215231169927896022895209222257180651365301003103160883052459488194146060721385124444 : Int) * (31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 : Int) = (4192106678059196608049950608196160574815281553235710416386110512839502146067760874814787331800825479238403540646272250103817009709060 : Int) * 1267025732391 * 24878897861623146815656125824399979190031232508086940603833299712204981614359901259303175174302041613532238105565009946269 := by decide +kernel
  have hBridge21 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0) = N3.frac (4192106678059196608049950608196160574815281553235710416386110512839502146067760874814787331800825479238403540646272250103817009709060) (31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4192106678059196608049950608196160574815281553235710416386110512839502146067760874814787331800825479238403540646272250103817009709060 : Int) * (31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 : Int) = (8384213356118393216099901216392321149630563106471420832772221025679004292135521749629574663601650958476807081292544500207634019418120 : Int) * 1 * 31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) = N3.frac (8384213356118393216099901216392321149630563106471420832772221025679004292135521749629574663601650958476807081292544500207634019418120) (31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (21687558190462656060218880021722702235575810991971233638591346797836327992985096179086057362212326030374550151196778146528948473343721653494975466953926548871 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (167514104615 : Int) * (488221121308931157693511155490071207356712143653916705313785649584231723278425253835317758225511777848879841654254943674719707275390625 : Int) * (21687558190462656060218880021722702235575810991971233638591346797836327992985096179086057362212326030374550151196778146528948473343721653494975466953926548871 : Int) = (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375 : Int) * 1267025732391 * 17116904286968298512831052197766857055630003482218072487452907116840024295813312400369665273434073325088418552408063084655170844820340123266117281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) = N3.frac (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375) (21687558190462656060218880021722702235575810991971233638591346797836327992985096179086057362212326030374550151196778146528948473343721653494975466953926548871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1267025732391 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (167514104615 : Int) * (167514104615 : Int) * (1605354206540949946576881 : Int) = (28060975244965164298225 : Int) * 1267025732391 * 1267025732391 := by decide +kernel
  have hBridge36 : (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) = N3.frac (28060975244965164298225) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G006082P08LogY ^ 2) = (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogY) := pow_two q11EdgeS005G006082P08LogY
  have hBridge38 : (q11EdgeS005G006082P08LogY ^ 2) = N3.frac (28060975244965164298225) (1605354206540949946576881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1605354206540949946576881 - (28060975244965164298225 : Int) * 1) * (1605354206540949946576881 : Int) = (1577293231295984782278656 : Int) * 1 * 1605354206540949946576881 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2)) = N3.frac (1577293231295984782278656) (1605354206540949946576881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (21687558190462656060218880021722702235575810991971233638591346797836327992985096179086057362212326030374550151196778146528948473343721653494975466953926548871 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1605354206540949946576881 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (21308467999010387073121912957151631362228404074775663972171568750384557071939039261188778426556834988765379399203195614810312269637923426729189606235513552896 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1577293231295984782278656 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375 : Int) * 1605354206540949946576881 * (21308467999010387073121912957151631362228404074775663972171568750384557071939039261188778426556834988765379399203195614810312269637923426729189606235513552896 : Int) = (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375 : Int) * 21687558190462656060218880021722702235575810991971233638591346797836327992985096179086057362212326030374550151196778146528948473343721653494975466953926548871 * (1577293231295984782278656 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))) = N3.frac (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375) (21308467999010387073121912957151631362228404074775663972171568750384557071939039261188778426556834988765379399203195614810312269637923426729189606235513552896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (21308467999010387073121912957151631362228404074775663972171568750384557071939039261188778426556834988765379399203195614810312269637923426729189606235513552896 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10654233999505193536560956478575815681114202037387831986085784375192278535969519630594389213278417494382689699601597807405156134818961713364594803117756776448 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375 : Int) * (10654233999505193536560956478575815681114202037387831986085784375192278535969519630594389213278417494382689699601597807405156134818961713364594803117756776448 : Int) = (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375 : Int) * 1 * 21308467999010387073121912957151631362228404074775663972171568750384557071939039261188778426556834988765379399203195614810312269637923426729189606235513552896 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2)))) = N3.frac (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375) (10654233999505193536560956478575815681114202037387831986085784375192278535969519630594389213278417494382689699601597807405156134818961713364594803117756776448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G006082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G006082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G006082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G006082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1434539837007 : Int) * 549755813888 - (717269918503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G006082P08LogUp - q11EdgeS005G006082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1434539837006 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (717269918503 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1434539837006 : Int) = (1 : Int) * 1099511627776 * (717269918503 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G006082P08LogUp - q11EdgeS005G006082P08LogDown) / q11EdgeS005G006082P08LogDown) = N3.frac (1) (1434539837006) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (10654233999505193536560956478575815681114202037387831986085784375192278535969519630594389213278417494382689699601597807405156134818961713364594803117756776448 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((8384213356118393216099901216392321149630563106471420832772221025679004292135521749629574663601650958476807081292544500207634019418120 : Int) * 10654233999505193536560956478575815681114202037387831986085784375192278535969519630594389213278417494382689699601597807405156134818961713364594803117756776448 - (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375 : Int) * 31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179) * (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 : Int) = (19836544463947912960777416823620687053555029882026510477961089719782915472542575180756968309582514042648560349576098142474235193213895530425927988148541829455 : Int) * 31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 * 10654233999505193536560956478575815681114202037387831986085784375192278535969519630594389213278417494382689699601597807405156134818961713364594803117756776448 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))))) = N3.frac (19836544463947912960777416823620687053555029882026510477961089719782915472542575180756968309582514042648560349576098142474235193213895530425927988148541829455) (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G006082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((19836544463947912960777416823620687053555029882026510477961089719782915472542575180756968309582514042648560349576098142474235193213895530425927988148541829455 : Int) * 1 + (0 : Int) * 74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136) * (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 : Int) = (19836544463947912960777416823620687053555029882026510477961089719782915472542575180756968309582514042648560349576098142474235193213895530425927988148541829455 : Int) * 74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))))) + ((q11EdgeS005G006082P08LogK : Rat) * L2.lo)) = N3.frac (19836544463947912960777416823620687053555029882026510477961089719782915472542575180756968309582514042648560349576098142474235193213895530425927988148541829455) (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (10654233999505193536560956478575815681114202037387831986085784375192278535969519630594389213278417494382689699601597807405156134818961713364594803117756776448 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((8384213356118393216099901216392321149630563106471420832772221025679004292135521749629574663601650958476807081292544500207634019418120 : Int) * 10654233999505193536560956478575815681114202037387831986085784375192278535969519630594389213278417494382689699601597807405156134818961713364594803117756776448 + (81783923990196899683703889807433319822951635654483111328429615706138724147663858743427348933155656716491897455435497294607929575331961771240234375 : Int) * 31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179) * (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 : Int) = (19836544465092887896640173419192541510859096359547833377123853278380930092428517318824262331990496927712739543606984706850332155338406544480575452945905110705 : Int) * 31522203784203951366144822287866032291374481334723263748874402349930726351453043415731048727531813357632243362192905100034679282899179 * 10654233999505193536560956478575815681114202037387831986085784375192278535969519630594389213278417494382689699601597807405156134818961713364594803117756776448 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))))) = N3.frac (19836544465092887896640173419192541510859096359547833377123853278380930092428517318824262331990496927712739543606984706850332155338406544480575452945905110705) (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1434539837006 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((19836544465092887896640173419192541510859096359547833377123853278380930092428517318824262331990496927712739543606984706850332155338406544480575452945905110705 : Int) * 1434539837006 + (1 : Int) * 74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136) * (944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584 : Int) = (251095499558795904316847578855658013413371203771835379490746167539664056857618285538753779263718815119239084304107564287960165742703704784546345873418748159 : Int) * 74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 * 1434539837006 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))))) + ((q11EdgeS005G006082P08LogUp - q11EdgeS005G006082P08LogDown) / q11EdgeS005G006082P08LogDown)) = N3.frac (251095499558795904316847578855658013413371203771835379490746167539664056857618285538753779263718815119239084304107564287960165742703704784546345873418748159) (944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G006082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((251095499558795904316847578855658013413371203771835379490746167539664056857618285538753779263718815119239084304107564287960165742703704784546345873418748159 : Int) * 1 + (0 : Int) * 944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584) * (944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584 : Int) = (251095499558795904316847578855658013413371203771835379490746167539664056857618285538753779263718815119239084304107564287960165742703704784546345873418748159 : Int) * 944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))))) + ((q11EdgeS005G006082P08LogUp - q11EdgeS005G006082P08LogDown) / q11EdgeS005G006082P08LogDown)) + ((q11EdgeS005G006082P08LogK : Rat) * L2.hi)) = N3.frac (251095499558795904316847578855658013413371203771835379490746167539664056857618285538753779263718815119239084304107564287960165742703704784546345873418748159) (944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 : Nat) := by decide +kernel
  have hInt113 : (292445925978 : Int) * 74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 ≤ (19836544463947912960777416823620687053555029882026510477961089719782915472542575180756968309582514042648560349576098142474235193213895530425927988148541829455 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (19836544463947912960777416823620687053555029882026510477961089719782915472542575180756968309582514042648560349576098142474235193213895530425927988148541829455 : Int) * 1099511627776 < ((292445925978 : Int)+1) * 74579637996536354755926695350030709767799414261714823902600490626345949751786637414160724492948922460678827897211184651836092943732731993552163621824297435136 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))))) + ((q11EdgeS005G006082P08LogK : Rat) * L2.lo))) = N3.frac (292445925978) 1099511627776 := root129_rdn_cert (292445925978 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584 : Nat) := by decide +kernel
  have hInt117 : ((292445925996 : Int)-1) * 944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584 < (251095499558795904316847578855658013413371203771835379490746167539664056857618285538753779263718815119239084304107564287960165742703704784546345873418748159 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (251095499558795904316847578855658013413371203771835379490746167539664056857618285538753779263718815119239084304107564287960165742703704784546345873418748159 : Int) * 1099511627776 ≤ (292445925996 : Int) * 944046050589067781720591080380135566681005243819174986108866969953746199389704271065325626493024334945301618952040312048558138528262430298128653440813891584 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))))) + ((q11EdgeS005G006082P08LogUp - q11EdgeS005G006082P08LogDown) / q11EdgeS005G006082P08LogDown)) + ((q11EdgeS005G006082P08LogK : Rat) * L2.hi))) = N3.frac (292445925996) 1099511627776 := root129_rup_cert (292445925996 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G006082P08LogPositive.lo = N3.frac (146222962989) (549755813888) := by simp only [q11EdgeS005G006082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G006082P08LogPositive.hi = N3.frac (73111481499) (274877906944) := by simp only [q11EdgeS005G006082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (292445925978 : Int) * 549755813888 = (146222962989 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))))) + ((q11EdgeS005G006082P08LogK : Rat) * L2.lo))) = q11EdgeS005G006082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (292445925996 : Int) * 274877906944 = (73111481499 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P08LogY * q11EdgeS005G006082P08LogP6) / ((1 : Rat) - (q11EdgeS005G006082P08LogY ^ 2))))) + ((q11EdgeS005G006082P08LogUp - q11EdgeS005G006082P08LogDown) / q11EdgeS005G006082P08LogDown)) + ((q11EdgeS005G006082P08LogK : Rat) * L2.hi))) = q11EdgeS005G006082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G006082P08LogValue : QI := ⟨((146222962989 : Rat) / 549755813888), ((73111481499 : Rat) / 274877906944)⟩
theorem q11EdgeS005G006082P08LogValue_exact : logI q11EdgeS005G006082P08LogArgument = q11EdgeS005G006082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082P08LogArgument q11EdgeS005G006082P08LogK q11EdgeS005G006082P08LogPositive q11EdgeS005G006082P08LogValue q11EdgeS005G006082P08LogK_exact q11EdgeS005G006082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P08LogArgument = N3.frac (113202612742612163129024141227494953378975441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (113202612742612163129024141227494953378975441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P08LogPositive.lo = N3.frac (146222962989) (549755813888) := by simp only [q11EdgeS005G006082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082P08LogPositive.hi = N3.frac (73111481499) (274877906944) := by simp only [q11EdgeS005G006082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082P08LogValue.lo = N3.frac (146222962989) (549755813888) := by simp only [q11EdgeS005G006082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082P08LogValue.hi = N3.frac (73111481499) (274877906944) := by simp only [q11EdgeS005G006082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (146222962989 : Int) * 549755813888 = (146222962989 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P08LogPositive.lo = q11EdgeS005G006082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (73111481499 : Int) * 274877906944 = (73111481499 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082P08LogPositive.hi = q11EdgeS005G006082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082P08AtanMagnitude : Rat := ((259531832346802918729 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P08AtanReduced : Rat := ((259531832346802918729 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P08AtanRatio : Rat := ((259531832346802918729 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P08AtanDown : Rat := ((13414098219 : Rat) / 549755813888)
def q11EdgeS005G006082P08AtanUp : Rat := ((26828196439 : Rat) / 1099511627776)
def q11EdgeS005G006082P08AtanIndex : Nat := 0
theorem q11EdgeS005G006082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082P08AtanArgument = q11EdgeS005G006082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082P08AtanArgument = N3.frac (-259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-259531832346802918729 : Int) * 1 < (0 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G006082P08AtanArgument) = N3.frac (259531832346802918729) (10636505815850000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-259531832346802918729) (10636505815850000000000))
  have hBridge8 : q11EdgeS005G006082P08AtanMagnitude = N3.frac (259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (259531832346802918729 : Int) * 10636505815850000000000 = (259531832346802918729 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G006082P08AtanArgument) = q11EdgeS005G006082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G006082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082P08AtanMagnitude = q11EdgeS005G006082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G006082P08AtanMagnitude = N3.frac (259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (259531832346802918729 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P08AtanReduced = N3.frac (259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (259531832346802918729 : Int) * 10636505815850000000000 = (259531832346802918729 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P08AtanMagnitude = q11EdgeS005G006082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P08AtanIndex_exact : atIdx q11EdgeS005G006082P08AtanReduced = q11EdgeS005G006082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G006082P08AtanReduced = N3.frac (259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (259531832346802918729 : Int) * 8 < (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G006082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G006082P08AtanIndex]
theorem q11EdgeS005G006082P08AtanRatio_exact : (q11EdgeS005G006082P08AtanReduced - (q11EdgeS005G006082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082P08AtanReduced * ((q11EdgeS005G006082P08AtanIndex : Rat) / 4)) = q11EdgeS005G006082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G006082P08AtanReduced = N3.frac (259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G006082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G006082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G006082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((259531832346802918729 : Int) * 1 - (0 : Int) * 10636505815850000000000) * (10636505815850000000000 : Int) = (259531832346802918729 : Int) * 10636505815850000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082P08AtanReduced - ((q11EdgeS005G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (259531832346802918729) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (259531832346802918729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10636505815850000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P08AtanReduced * ((q11EdgeS005G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082P08AtanReduced * ((q11EdgeS005G006082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (259531832346802918729 : Int) * 1 * (10636505815850000000000 : Int) = (259531832346802918729 : Int) * 10636505815850000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082P08AtanReduced - ((q11EdgeS005G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P08AtanReduced * ((q11EdgeS005G006082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259531832346802918729) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082P08AtanRatio = N3.frac (259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (259531832346802918729 : Int) * 10636505815850000000000 = (259531832346802918729 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082P08AtanReduced - ((q11EdgeS005G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P08AtanReduced * ((q11EdgeS005G006082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082P08AtanDown_exact : rdn q11EdgeS005G006082P08AtanRatio = q11EdgeS005G006082P08AtanDown := by
  have hBridge1 : q11EdgeS005G006082P08AtanRatio = N3.frac (259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10636505815850000000000 : Nat) := by decide +kernel
  have hInt3 : (26828196438 : Int) * 10636505815850000000000 ≤ (259531832346802918729 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (259531832346802918729 : Int) * 1099511627776 < ((26828196438 : Int)+1) * 10636505815850000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082P08AtanRatio) = N3.frac (26828196438) 1099511627776 := root129_rdn_cert (26828196438 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26828196438 : Int) * 549755813888 = (13414098219 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082P08AtanRatio) = q11EdgeS005G006082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082P08AtanUp_exact : rup q11EdgeS005G006082P08AtanRatio = q11EdgeS005G006082P08AtanUp := by
  have hBridge1 : q11EdgeS005G006082P08AtanRatio = N3.frac (259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (10636505815850000000000 : Nat) := by decide +kernel
  have hInt3 : ((26828196439 : Int)-1) * 10636505815850000000000 < (259531832346802918729 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (259531832346802918729 : Int) * 1099511627776 ≤ (26828196439 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082P08AtanRatio) = N3.frac (26828196439) 1099511627776 := root129_rup_cert (26828196439 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P08AtanUp = N3.frac (26828196439) (1099511627776) := by simp only [q11EdgeS005G006082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26828196439 : Int) * 1099511627776 = (26828196439 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082P08AtanRatio) = q11EdgeS005G006082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082P08AtanH0 : Rat := ((970672828376011988054410164242248322979073836479430094213341258276392537418179152318903561363264282199079602109359663893 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G006082P08AtanH1 : Rat := ((3211177237739600436674191259752302111520294471937326835199939011000899493602029590181550652366281 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G006082P08AtanH2 : Rat := ((2124834300400555468376067013482338866739518445925715284398218219988757413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G006082P08AtanH3 : Rat := ((1004317326105071957436352330667434520566110424791 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G006082P08AtanH4 : Rat := ((3322926561660969419694335 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G006082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P08AtanP1 : Rat := ((179938031028978971961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G006082P08AtanP2 : Rat := ((32377695010585799310972878397916424185521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G006082P08AtanP3 : Rat := ((5825978689461605200451191909740972033228110106444595321176681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G006082P08AtanP4 : Rat := ((1048315134198512562955839167131847102586546377728643455776023235467481828226041441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G006082P08AtanP5 : Rat := ((188631761145560208587267887456187995538017552274668973789397671571767565535970776445382144288763035801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G006082P08AtanP6 : Rat := ((33942027690060762842333513862683814215136239538384510077348309660608129975762980267999369153404044494888568132850418175761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G006082P08AtanH6_exact : hsum (-q11EdgeS005G006082P08AtanDown ^ 2) 6 0 = q11EdgeS005G006082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge8 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (-179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082P08AtanH5_exact : hsum (-q11EdgeS005G006082P08AtanDown ^ 2) 5 1 = q11EdgeS005G006082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge8 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (-179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-179938031028978971961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH6)) = q11EdgeS005G006082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P08AtanDown ^ 2) 5 0 q11EdgeS005G006082P08AtanH6 q11EdgeS005G006082P08AtanH5 q11EdgeS005G006082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_33cf1677d49ba27e : q11EdgeS005G006082P08AtanH4 = N3.frac (3322926561660969419694335) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanH4_exact : hsum (-q11EdgeS005G006082P08AtanDown ^ 2) 4 2 = q11EdgeS005G006082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge8 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (-179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P08AtanH4 = N3.frac (3322926561660969419694335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_33cf1677d49ba27e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-179938031028978971961 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-179938031028978971961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH5) = N3.frac (-179938031028978971961) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-179938031028978971961 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322926561660969419694335 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH5)) = N3.frac (3322926561660969419694335) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322926561660969419694335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322926561660969419694335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH5)) = q11EdgeS005G006082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P08AtanDown ^ 2) 4 1 q11EdgeS005G006082P08AtanH5 q11EdgeS005G006082P08AtanH4 q11EdgeS005G006082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a121b4d153fd84aa : q11EdgeS005G006082P08AtanH3 = N3.frac (1004317326105071957436352330667434520566110424791) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanH3_exact : hsum (-q11EdgeS005G006082P08AtanDown ^ 2) 3 3 = q11EdgeS005G006082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge8 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (-179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P08AtanH3 = N3.frac (1004317326105071957436352330667434520566110424791) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a121b4d153fd84aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P08AtanH4 = N3.frac (3322926561660969419694335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_33cf1677d49ba27e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-179938031028978971961 : Int) * (3322926561660969419694335 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-66435651417685546954427403572865063906171215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH4) = N3.frac (-66435651417685546954427403572865063906171215) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-66435651417685546954427403572865063906171215 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004317326105071957436352330667434520566110424791 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH4)) = N3.frac (1004317326105071957436352330667434520566110424791) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004317326105071957436352330667434520566110424791 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004317326105071957436352330667434520566110424791 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH4)) = q11EdgeS005G006082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P08AtanDown ^ 2) 3 2 q11EdgeS005G006082P08AtanH4 q11EdgeS005G006082P08AtanH3 q11EdgeS005G006082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c3e7d80d6d0f0944 : q11EdgeS005G006082P08AtanH2 = N3.frac (2124834300400555468376067013482338866739518445925715284398218219988757413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanH2_exact : hsum (-q11EdgeS005G006082P08AtanDown ^ 2) 2 4 = q11EdgeS005G006082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge8 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (-179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P08AtanH2 = N3.frac (2124834300400555468376067013482338866739518445925715284398218219988757413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c3e7d80d6d0f0944
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P08AtanH3 = N3.frac (1004317326105071957436352330667434520566110424791) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a121b4d153fd84aa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-179938031028978971961 : Int) * (1004317326105071957436352330667434520566110424791 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-180714882187635630767558419796994523084623500552754918367848188285151 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH3) = N3.frac (-180714882187635630767558419796994523084623500552754918367848188285151) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-180714882187635630767558419796994523084623500552754918367848188285151 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124834300400555468376067013482338866739518445925715284398218219988757413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH3)) = N3.frac (2124834300400555468376067013482338866739518445925715284398218219988757413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124834300400555468376067013482338866739518445925715284398218219988757413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124834300400555468376067013482338866739518445925715284398218219988757413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH3)) = q11EdgeS005G006082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P08AtanDown ^ 2) 2 3 q11EdgeS005G006082P08AtanH3 q11EdgeS005G006082P08AtanH2 q11EdgeS005G006082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee714ca21c6460df : q11EdgeS005G006082P08AtanH1 = N3.frac (3211177237739600436674191259752302111520294471937326835199939011000899493602029590181550652366281) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanH1_exact : hsum (-q11EdgeS005G006082P08AtanDown ^ 2) 1 5 = q11EdgeS005G006082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge8 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (-179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P08AtanH1 = N3.frac (3211177237739600436674191259752302111520294471937326835199939011000899493602029590181550652366281) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ee714ca21c6460df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P08AtanH2 = N3.frac (2124834300400555468376067013482338866739518445925715284398218219988757413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c3e7d80d6d0f0944
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-179938031028978971961 : Int) * (2124834300400555468376067013482338866739518445925715284398218219988757413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-382338500276913975898951013916957777143042046035998201076344004328546957587287333806557896893 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH2) = N3.frac (-382338500276913975898951013916957777143042046035998201076344004328546957587287333806557896893) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-382338500276913975898951013916957777143042046035998201076344004328546957587287333806557896893 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211177237739600436674191259752302111520294471937326835199939011000899493602029590181550652366281 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH2)) = N3.frac (3211177237739600436674191259752302111520294471937326835199939011000899493602029590181550652366281) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211177237739600436674191259752302111520294471937326835199939011000899493602029590181550652366281 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211177237739600436674191259752302111520294471937326835199939011000899493602029590181550652366281 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH2)) = q11EdgeS005G006082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P08AtanDown ^ 2) 1 4 q11EdgeS005G006082P08AtanH2 q11EdgeS005G006082P08AtanH1 q11EdgeS005G006082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5060e924b643155b : q11EdgeS005G006082P08AtanH0 = N3.frac (970672828376011988054410164242248322979073836479430094213341258276392537418179152318903561363264282199079602109359663893) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanH0_exact : hsum (-q11EdgeS005G006082P08AtanDown ^ 2) 0 6 = q11EdgeS005G006082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge8 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (-179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P08AtanH0 = N3.frac (970672828376011988054410164242248322979073836479430094213341258276392537418179152318903561363264282199079602109359663893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5060e924b643155b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P08AtanH1 = N3.frac (3211177237739600436674191259752302111520294471937326835199939011000899493602029590181550652366281) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ee714ca21c6460df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-179938031028978971961 : Int) * (3211177237739600436674191259752302111520294471937326835199939011000899493602029590181550652366281 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-192604303147979736145383825290321178090939144838511684904691204222047031512117146343959157100039190395711571800282347 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH1) = N3.frac (-192604303147979736145383825290321178090939144838511684904691204222047031512117146343959157100039190395711571800282347) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-192604303147979736145383825290321178090939144838511684904691204222047031512117146343959157100039190395711571800282347 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970672828376011988054410164242248322979073836479430094213341258276392537418179152318903561363264282199079602109359663893 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH1)) = N3.frac (970672828376011988054410164242248322979073836479430094213341258276392537418179152318903561363264282199079602109359663893) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970672828376011988054410164242248322979073836479430094213341258276392537418179152318903561363264282199079602109359663893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970672828376011988054410164242248322979073836479430094213341258276392537418179152318903561363264282199079602109359663893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P08AtanDown ^ 2)) * q11EdgeS005G006082P08AtanH1)) = q11EdgeS005G006082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P08AtanDown ^ 2) 0 5 q11EdgeS005G006082P08AtanH1 q11EdgeS005G006082P08AtanH0 q11EdgeS005G006082P08AtanH1_exact hBridge33
theorem q11EdgeS005G006082P08AtanP0_exact : (q11EdgeS005G006082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G006082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_991a4f45e05ea9ad : q11EdgeS005G006082P08AtanP1 = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanP1_exact : (q11EdgeS005G006082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G006082P08AtanP1 = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_991a4f45e05ea9ad
  have hBridge2 : q11EdgeS005G006082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge10 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (179938031028978971961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P08AtanP0 * (q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179938031028978971961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (179938031028978971961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P08AtanP0 * (q11EdgeS005G006082P08AtanDown ^ 2)) = q11EdgeS005G006082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08AtanDown ^ 2) 0 q11EdgeS005G006082P08AtanP0 q11EdgeS005G006082P08AtanP1 q11EdgeS005G006082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b235b0247a186ef : q11EdgeS005G006082P08AtanP2 = N3.frac (32377695010585799310972878397916424185521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanP2_exact : (q11EdgeS005G006082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G006082P08AtanP2 = N3.frac (32377695010585799310972878397916424185521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b235b0247a186ef
  have hBridge2 : q11EdgeS005G006082P08AtanP1 = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_991a4f45e05ea9ad
  have hBridge3 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge10 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179938031028978971961 : Int) * (179938031028978971961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (32377695010585799310972878397916424185521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P08AtanP1 * (q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (32377695010585799310972878397916424185521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32377695010585799310972878397916424185521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (32377695010585799310972878397916424185521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P08AtanP1 * (q11EdgeS005G006082P08AtanDown ^ 2)) = q11EdgeS005G006082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08AtanDown ^ 2) 1 q11EdgeS005G006082P08AtanP1 q11EdgeS005G006082P08AtanP2 q11EdgeS005G006082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ed047c27f47b667d : q11EdgeS005G006082P08AtanP3 = N3.frac (5825978689461605200451191909740972033228110106444595321176681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanP3_exact : (q11EdgeS005G006082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G006082P08AtanP3 = N3.frac (5825978689461605200451191909740972033228110106444595321176681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed047c27f47b667d
  have hBridge2 : q11EdgeS005G006082P08AtanP2 = N3.frac (32377695010585799310972878397916424185521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b235b0247a186ef
  have hBridge3 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge10 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32377695010585799310972878397916424185521 : Int) * (179938031028978971961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5825978689461605200451191909740972033228110106444595321176681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P08AtanP2 * (q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (5825978689461605200451191909740972033228110106444595321176681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5825978689461605200451191909740972033228110106444595321176681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5825978689461605200451191909740972033228110106444595321176681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P08AtanP2 * (q11EdgeS005G006082P08AtanDown ^ 2)) = q11EdgeS005G006082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08AtanDown ^ 2) 2 q11EdgeS005G006082P08AtanP2 q11EdgeS005G006082P08AtanP3 q11EdgeS005G006082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed6b606e12c0a8a7 : q11EdgeS005G006082P08AtanP4 = N3.frac (1048315134198512562955839167131847102586546377728643455776023235467481828226041441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanP4_exact : (q11EdgeS005G006082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G006082P08AtanP4 = N3.frac (1048315134198512562955839167131847102586546377728643455776023235467481828226041441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed6b606e12c0a8a7
  have hBridge2 : q11EdgeS005G006082P08AtanP3 = N3.frac (5825978689461605200451191909740972033228110106444595321176681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed047c27f47b667d
  have hBridge3 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge10 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5825978689461605200451191909740972033228110106444595321176681 : Int) * (179938031028978971961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1048315134198512562955839167131847102586546377728643455776023235467481828226041441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P08AtanP3 * (q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (1048315134198512562955839167131847102586546377728643455776023235467481828226041441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1048315134198512562955839167131847102586546377728643455776023235467481828226041441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1048315134198512562955839167131847102586546377728643455776023235467481828226041441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P08AtanP3 * (q11EdgeS005G006082P08AtanDown ^ 2)) = q11EdgeS005G006082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08AtanDown ^ 2) 3 q11EdgeS005G006082P08AtanP3 q11EdgeS005G006082P08AtanP4 q11EdgeS005G006082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bfa6ce2c710a2db5 : q11EdgeS005G006082P08AtanP5 = N3.frac (188631761145560208587267887456187995538017552274668973789397671571767565535970776445382144288763035801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanP5_exact : (q11EdgeS005G006082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G006082P08AtanP5 = N3.frac (188631761145560208587267887456187995538017552274668973789397671571767565535970776445382144288763035801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bfa6ce2c710a2db5
  have hBridge2 : q11EdgeS005G006082P08AtanP4 = N3.frac (1048315134198512562955839167131847102586546377728643455776023235467481828226041441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed6b606e12c0a8a7
  have hBridge3 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge10 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1048315134198512562955839167131847102586546377728643455776023235467481828226041441 : Int) * (179938031028978971961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (188631761145560208587267887456187995538017552274668973789397671571767565535970776445382144288763035801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P08AtanP4 * (q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (188631761145560208587267887456187995538017552274668973789397671571767565535970776445382144288763035801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188631761145560208587267887456187995538017552274668973789397671571767565535970776445382144288763035801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (188631761145560208587267887456187995538017552274668973789397671571767565535970776445382144288763035801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P08AtanP4 * (q11EdgeS005G006082P08AtanDown ^ 2)) = q11EdgeS005G006082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08AtanDown ^ 2) 4 q11EdgeS005G006082P08AtanP4 q11EdgeS005G006082P08AtanP5 q11EdgeS005G006082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4b76a59aa641ed51 : q11EdgeS005G006082P08AtanP6 = N3.frac (33942027690060762842333513862683814215136239538384510077348309660608129975762980267999369153404044494888568132850418175761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanP6_exact : (q11EdgeS005G006082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G006082P08AtanP6 = N3.frac (33942027690060762842333513862683814215136239538384510077348309660608129975762980267999369153404044494888568132850418175761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4b76a59aa641ed51
  have hBridge2 : q11EdgeS005G006082P08AtanP5 = N3.frac (188631761145560208587267887456187995538017552274668973789397671571767565535970776445382144288763035801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bfa6ce2c710a2db5
  have hBridge3 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13414098219 : Int) * (13414098219 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (179938031028978971961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P08AtanDown ^ 2) = (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanDown) := pow_two q11EdgeS005G006082P08AtanDown
  have hBridge10 : (q11EdgeS005G006082P08AtanDown ^ 2) = N3.frac (179938031028978971961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188631761145560208587267887456187995538017552274668973789397671571767565535970776445382144288763035801 : Int) * (179938031028978971961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (33942027690060762842333513862683814215136239538384510077348309660608129975762980267999369153404044494888568132850418175761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P08AtanP5 * (q11EdgeS005G006082P08AtanDown ^ 2)) = N3.frac (33942027690060762842333513862683814215136239538384510077348309660608129975762980267999369153404044494888568132850418175761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33942027690060762842333513862683814215136239538384510077348309660608129975762980267999369153404044494888568132850418175761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (33942027690060762842333513862683814215136239538384510077348309660608129975762980267999369153404044494888568132850418175761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P08AtanP5 * (q11EdgeS005G006082P08AtanDown ^ 2)) = q11EdgeS005G006082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P08AtanDown ^ 2) 5 q11EdgeS005G006082P08AtanP5 q11EdgeS005G006082P08AtanP6 q11EdgeS005G006082P08AtanP5_exact hBridge19
def q11EdgeS005G006082P08AtanSeries : QI := ⟨((51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Rat) / (5005 * 2 ^ 507)), ((51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G006082P08AtanShifted : QI := ⟨((51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Rat) / (5005 * 2 ^ 507)), ((51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G006082P08AtanPositive : QI := ⟨((51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Rat) / (5005 * 2 ^ 507)), ((51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G006082P08AtanValue : QI := ⟨((-26822874151 : Rat) / 1099511627776), ((-26822874149 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3717aa0f715fa29b : q11EdgeS005G006082P08AtanSeries.lo = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_207ceb24b73fdeaf : q11EdgeS005G006082P08AtanSeries.hi = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanSeries_exact : atser q11EdgeS005G006082P08AtanRatio = q11EdgeS005G006082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082P08AtanRatio q11EdgeS005G006082P08AtanDown q11EdgeS005G006082P08AtanUp q11EdgeS005G006082P08AtanH0 q11EdgeS005G006082P08AtanP6 q11EdgeS005G006082P08AtanSeries
    q11EdgeS005G006082P08AtanDown_exact q11EdgeS005G006082P08AtanUp_exact q11EdgeS005G006082P08AtanH0_exact q11EdgeS005G006082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P08AtanDown = N3.frac (13414098219) (549755813888) := by simp only [q11EdgeS005G006082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P08AtanUp = N3.frac (26828196439) (1099511627776) := by simp only [q11EdgeS005G006082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P08AtanH0 = N3.frac (970672828376011988054410164242248322979073836479430094213341258276392537418179152318903561363264282199079602109359663893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5060e924b643155b
  have hBridge7 : q11EdgeS005G006082P08AtanP6 = N3.frac (33942027690060762842333513862683814215136239538384510077348309660608129975762980267999369153404044494888568132850418175761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4b76a59aa641ed51
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (13414098219 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G006082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (13414098219 : Int) * (970672828376011988054410164242248322979073836479430094213341258276392537418179152318903561363264282199079602109359663893 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (13020700658350355071283312659257440713829331124188220456922183178684576145926087825343933982515720619872987094094390110657529906567 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanH0) = N3.frac (13020700658350355071283312659257440713829331124188220456922183178684576145926087825343933982515720619872987094094390110657529906567) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13414098219 : Int) * (33942027690060762842333513862683814215136239538384510077348309660608129975762980267999369153404044494888568132850418175761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (455301693186492762845127366109438762823385913634201038765745512861024010764802706779102480453800731046281496394328949844880859069659 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanP6) = N3.frac (455301693186492762845127366109438762823385913634201038765745512861024010764802706779102480453800731046281496394328949844880859069659) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (455301693186492762845127366109438762823385913634201038765745512861024010764802706779102480453800731046281496394328949844880859069659 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (455301693186492762845127366109438762823385913634201038765745512861024010764802706779102480453800731046281496394328949844880859069659 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanP6) / (13 : Rat)) = N3.frac (455301693186492762845127366109438762823385913634201038765745512861024010764802706779102480453800731046281496394328949844880859069659) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13020700658350355071283312659257440713829331124188220456922183178684576145926087825343933982515720619872987094094390110657529906567 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (455301693186492762845127366109438762823385913634201038765745512861024010764802706779102480453800731046281496394328949844880859069659 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanH0) - ((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanP6) / (13 : Rat))) = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13020700658350355071283312659257440713829331124188220456922183178684576145926087825343933982515720619872987094094390110657529906567 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (455301693186492762845127366109438762823385913634201038765745512861024010764802706779102480453800731046281496394328949844880859069659 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (51158448949897070253172867155748455664153651220644990596232595323815665315571873527420584096348707110700453525358359414707117900451524755098637861854856539 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanH0) + ((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanP6) / (13 : Rat))) = N3.frac (51158448949897070253172867155748455664153651220644990596232595323815665315571873527420584096348707110700453525358359414707117900451524755098637861854856539) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((26828196439 : Int) * 549755813888 - (13414098219 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G006082P08AtanUp - q11EdgeS005G006082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((51158448949897070253172867155748455664153651220644990596232595323815665315571873527420584096348707110700453525358359414707117900451524755098637861854856539 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanH0) + ((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P08AtanUp - q11EdgeS005G006082P08AtanDown)) = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G006082P08AtanSeries.lo = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3717aa0f715fa29b
  have hBridge52 : q11EdgeS005G006082P08AtanSeries.hi = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_207ceb24b73fdeaf
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanH0) - ((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanP6) / (13 : Rat))) = q11EdgeS005G006082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanH0) + ((q11EdgeS005G006082P08AtanDown * q11EdgeS005G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P08AtanUp - q11EdgeS005G006082P08AtanDown)) = q11EdgeS005G006082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_729c0147c3f7169c : q11EdgeS005G006082P08AtanShifted.lo = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82035ec1584f6da5 : q11EdgeS005G006082P08AtanShifted.hi = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanShifted_exact : atanS q11EdgeS005G006082P08AtanReduced = q11EdgeS005G006082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082P08AtanReduced q11EdgeS005G006082P08AtanRatio q11EdgeS005G006082P08AtanIndex q11EdgeS005G006082P08AtanSeries q11EdgeS005G006082P08AtanShifted
    q11EdgeS005G006082P08AtanIndex_exact q11EdgeS005G006082P08AtanRatio_exact q11EdgeS005G006082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P08AtanSeries.lo = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3717aa0f715fa29b
  have hBridge5 : q11EdgeS005G006082P08AtanSeries.hi = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_207ceb24b73fdeaf
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G006082P08AtanSeries.lo) = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G006082P08AtanSeries.hi) = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G006082P08AtanShifted.lo = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_729c0147c3f7169c
  have hBridge17 : q11EdgeS005G006082P08AtanShifted.hi = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82035ec1584f6da5
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G006082P08AtanSeries.lo) = q11EdgeS005G006082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G006082P08AtanSeries.hi) = q11EdgeS005G006082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G006082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f19e70f16da53d4f : q11EdgeS005G006082P08AtanPositive.lo = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b04d727301e5da5a : q11EdgeS005G006082P08AtanPositive.hi = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P08AtanPositive_exact : atanP q11EdgeS005G006082P08AtanMagnitude = q11EdgeS005G006082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082P08AtanMagnitude q11EdgeS005G006082P08AtanReduced q11EdgeS005G006082P08AtanShifted q11EdgeS005G006082P08AtanPositive
    q11EdgeS005G006082P08AtanReduced_exact q11EdgeS005G006082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P08AtanMagnitude = N3.frac (259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (259531832346802918729 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P08AtanShifted.lo = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_729c0147c3f7169c
  have hBridge10 : q11EdgeS005G006082P08AtanShifted.hi = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82035ec1584f6da5
  have hBridge11 : q11EdgeS005G006082P08AtanPositive.lo = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f19e70f16da53d4f
  have hBridge12 : q11EdgeS005G006082P08AtanPositive.hi = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b04d727301e5da5a
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt15 : (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082P08AtanShifted.lo = q11EdgeS005G006082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082P08AtanShifted.hi = q11EdgeS005G006082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082P08AtanValue_exact : atanI q11EdgeS005G006082P08AtanArgument = q11EdgeS005G006082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082P08AtanArgument q11EdgeS005G006082P08AtanMagnitude q11EdgeS005G006082P08AtanPositive q11EdgeS005G006082P08AtanValue
    q11EdgeS005G006082P08AtanMagnitude_exact q11EdgeS005G006082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P08AtanArgument = N3.frac (-259531832346802918729) (10636505815850000000000) := by simp only [q11EdgeS005G006082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-259531832346802918729 : Int) * 1 < (0 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P08AtanPositive.lo = N3.frac (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f19e70f16da53d4f
  have hBridge10 : q11EdgeS005G006082P08AtanPositive.hi = N3.frac (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b04d727301e5da5a
  have hBridge11 : (-q11EdgeS005G006082P08AtanPositive.hi) = N3.frac (-51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179) (((5005 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((5005 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (-26822874151 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) ≤ (-51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1377418328398459940329323174938803337653733187914597998157965349953117331398870832722790770736535249818103379855509849573563624446518080731635242780627828736 rfl
  have hInt14 : (-51158448951804339722695760358637236686506531757787536214401318542815919292979708677908001934325041588951524975023268324651287840343091786138046781283321179 : Int) * 1099511627776 < ((-26822874151 : Int)+1) * ((5005 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 719646630644124387275926672436829783222336372462431028576610432103989823929819874117627381211131989419040665463970234317781318787037937474049145134230011903 rfl
  have hBridge15 : (rdn (-q11EdgeS005G006082P08AtanPositive.hi)) = N3.frac (-26822874151) 1099511627776 := root129_rdn_cert (-26822874151 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G006082P08AtanPositive.lo) = N3.frac (-51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109) (((5005 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((5005 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : ((-26822874149 : Int)-1) * ((5005 * 2 ^ 507 : Nat) : Int) < (-51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1377418328783929259798903356168266270595528220822292130572787738641204625031785021488306616266535234543043181873659375296740652229260205095114078229329084415 rfl
  have hInt19 : (-51158448949897070252822284851994856236762903148740722748858588170317330515722249482517595608059809026480544615408932851801481148227891463718079600371219109 : Int) * 1099511627776 ≤ (-26822874149 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 719646630258655067806346491207366850280541339554736896161788043415902530296905685352111535681132004694100863445820708594604291004295813110570309685528756224 rfl
  have hBridge20 : (rup (-q11EdgeS005G006082P08AtanPositive.lo)) = N3.frac (-26822874149) 1099511627776 := root129_rup_cert (-26822874149 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G006082P08AtanValue.lo = N3.frac (-26822874151) (1099511627776) := by simp only [q11EdgeS005G006082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G006082P08AtanValue.hi = N3.frac (-26822874149) (1099511627776) := by simp only [q11EdgeS005G006082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-26822874151 : Int) * 1099511627776 = (-26822874151 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G006082P08AtanPositive.hi)) = q11EdgeS005G006082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-26822874149 : Int) * 1099511627776 = (-26822874149 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G006082P08AtanPositive.lo)) = q11EdgeS005G006082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G006082P08 : EV := ⟨⟨((-4068047787 : Rat) / 1099511627776), ((-508505973 : Rat) / 137438953472)⟩, ⟨((146222962989 : Rat) / 1099511627776), ((73111481499 : Rat) / 549755813888)⟩, ⟨((-26822874151 : Rat) / 1099511627776), ((-26822874149 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G006082P08AtU_exact : edge q11EdgeS005G006082P08U q11EdgeS005G006082Y = q11EdgeS005G006082P08 := by
  refine q11Edge082_exact q11EdgeS005G006082P08U q11EdgeS005G006082Y q11EdgeS005G006082P08LogArgument q11EdgeS005G006082P08AtanArgument q11EdgeS005G006082P08LogValue q11EdgeS005G006082P08AtanValue q11EdgeS005G006082P08
    q11EdgeS005G006082P08LogArgument_exact q11EdgeS005G006082P08AtanArgument_exact q11EdgeS005G006082P08LogValue_exact q11EdgeS005G006082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P08U = N3.frac (-259531832346802918729) (9314763485464078645000) := by simp only [q11EdgeS005G006082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-259531832346802918729 : Int) * 1 < (0 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge19 : q11EdgeS005G006082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082P08LogValue.lo = N3.frac (146222962989) (549755813888) := by simp only [q11EdgeS005G006082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082P08LogValue.hi = N3.frac (73111481499) (274877906944) := by simp only [q11EdgeS005G006082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (146222962989 : Int) * (1099511627776 : Int) = (146222962989 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.lo) = N3.frac (146222962989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (73111481499 : Int) * (549755813888 : Int) = (73111481499 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.hi) = N3.frac (73111481499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082P08AtanValue.lo = N3.frac (-26822874151) (1099511627776) := by simp only [q11EdgeS005G006082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082P08AtanValue.hi = N3.frac (-26822874149) (1099511627776) := by simp only [q11EdgeS005G006082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((73111481499 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-476644332389 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.hi) - (1 : Rat)) = N3.frac (-476644332389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-259531832346802918729 : Int) * (-476644332389 : Int) * (5120845381125528212870015221760000 : Int) = (123704376962635752316140829413581 : Int) * 9314763485464078645000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.hi) - (1 : Rat))) = N3.frac (123704376962635752316140829413581) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (-26822874151 : Int) * (16002641816017275665218797568 : Int) = (-445783838913943954833359375 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082P08AtanValue.lo) = N3.frac (-445783838913943954833359375) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5120845381125528212870015221760000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((123704376962635752316140829413581 : Int) * 16002641816017275665218797568 + (-445783838913943954833359375 : Int) * 5120845381125528212870015221760000) * (5120845381125528212870015221760000 : Int) = (-18946451489826313230534170586419 : Int) * 5120845381125528212870015221760000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P08AtanValue.lo)) = N3.frac (-18946451489826313230534170586419) (5120845381125528212870015221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((146222962989 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-953288664787 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.lo) - (1 : Rat)) = N3.frac (-953288664787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-259531832346802918729 : Int) * (-953288664787 : Int) * (10241690762251056425740030443520000 : Int) = (247408753927607291123402885095723 : Int) * 9314763485464078645000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.lo) - (1 : Rat))) = N3.frac (247408753927607291123402885095723) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (-26822874149 : Int) * (16002641816017275665218797568 : Int) = (-445783838880704874158828125 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082P08AtanValue.hi) = N3.frac (-445783838880704874158828125) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((247408753927607291123402885095723 : Int) * 16002641816017275665218797568 + (-445783838880704874158828125 : Int) * 10241690762251056425740030443520000) * (10241690762251056425740030443520000 : Int) = (-37892902956043828338247114904277 : Int) * 10241690762251056425740030443520000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P08AtanValue.hi)) = N3.frac (-37892902956043828338247114904277) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5120845381125528212870015221760000 : Nat) := by decide +kernel
  have hInt79 : (-4068047787 : Int) * 5120845381125528212870015221760000 ≤ (-18946451489826313230534170586419 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-18946451489826313230534170586419 : Int) * 1099511627776 < ((-4068047787 : Int)+1) * 5120845381125528212870015221760000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P08AtanValue.lo))) = N3.frac (-4068047787) 1099511627776 := root129_rdn_cert (-4068047787 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10241690762251056425740030443520000 : Nat) := by decide +kernel
  have hInt83 : ((-4068047784 : Int)-1) * 10241690762251056425740030443520000 < (-37892902956043828338247114904277 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-37892902956043828338247114904277 : Int) * 1099511627776 ≤ (-4068047784 : Int) * 10241690762251056425740030443520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P08AtanValue.hi))) = N3.frac (-4068047784) 1099511627776 := root129_rup_cert (-4068047784 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082P08.g.lo = N3.frac (-4068047787) (1099511627776) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-4068047787 : Int) * 1099511627776 = (-4068047787 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P08AtanValue.lo))) = q11EdgeS005G006082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082P08.g.hi = N3.frac (-508505973) (137438953472) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-4068047784 : Int) * 137438953472 = (-508505973 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P08AtanValue.hi))) = q11EdgeS005G006082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082P08.l.lo = N3.frac (146222962989) (1099511627776) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (146222962989 : Int) * 1099511627776 = (146222962989 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.lo) = q11EdgeS005G006082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082P08.l.hi = N3.frac (73111481499) (549755813888) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (73111481499 : Int) * 549755813888 = (73111481499 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P08LogValue.hi) = q11EdgeS005G006082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082P08.a.lo = N3.frac (-26822874151) (1099511627776) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-26822874151 : Int) * 1099511627776 = (-26822874151 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082P08AtanValue.lo = q11EdgeS005G006082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082P08.a.hi = N3.frac (-26822874149) (1099511627776) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-26822874149 : Int) * 1099511627776 = (-26822874149 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082P08AtanValue.hi = q11EdgeS005G006082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082P08_exact : edge (q11EdgeS005G006082X - pinnedEdge 8) q11EdgeS005G006082Y = q11EdgeS005G006082P08 := by
  rw [q11EdgeS005G006082P08U_exact]
  exact q11EdgeS005G006082P08AtU_exact

end Li2Lean.P0.Q11Data
end
