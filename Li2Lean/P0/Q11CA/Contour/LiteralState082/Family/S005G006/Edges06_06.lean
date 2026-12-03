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

def q11EdgeS005G006082P06U : Rat := ((2069159039019216742521 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082P06LogArgument : Rat := ((117416675099365802625197794877831118409435441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082P06AtanArgument : Rat := ((2069159039019216742521 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082P06U_exact : q11EdgeS005G006082X - pinnedEdge 6 = q11EdgeS005G006082P06U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 32 - (32 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (2069159039019216742521 : Int) * 9314763485464078645000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - pinnedEdge 6) = N3.frac (2069159039019216742521) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082P06U = N3.frac (2069159039019216742521) (9314763485464078645000) := by simp only [q11EdgeS005G006082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2069159039019216742521 : Int) * 9314763485464078645000 = (2069159039019216742521 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - pinnedEdge 6) = q11EdgeS005G006082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082P06LogArgument_exact : q11EdgeS005G006082P06U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082P06LogArgument := by
  have hBridge1 : q11EdgeS005G006082P06U = N3.frac (2069159039019216742521) (9314763485464078645000) := by simp only [q11EdgeS005G006082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2069159039019216742521 : Int) * (2069159039019216742521 : Int) * (86764818790134910858443924638745036025000000 : Int) = (4281419128754928513975294877831118409435441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P06U * q11EdgeS005G006082P06U) = N3.frac (4281419128754928513975294877831118409435441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06U ^ 2) = (q11EdgeS005G006082P06U * q11EdgeS005G006082P06U) := pow_two q11EdgeS005G006082P06U
  have hBridge8 : (q11EdgeS005G006082P06U ^ 2) = N3.frac (4281419128754928513975294877831118409435441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4281419128754928513975294877831118409435441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (117416675099365802625197794877831118409435441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082P06U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (117416675099365802625197794877831118409435441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082P06LogArgument = N3.frac (117416675099365802625197794877831118409435441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (117416675099365802625197794877831118409435441 : Int) * 86764818790134910858443924638745036025000000 = (117416675099365802625197794877831118409435441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082P06U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082P06AtanArgument_exact : q11EdgeS005G006082P06U / q11EdgeS005G006082Y = q11EdgeS005G006082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G006082P06U = N3.frac (2069159039019216742521) (9314763485464078645000) := by simp only [q11EdgeS005G006082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2069159039019216742521 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (2069159039019216742521 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P06U / q11EdgeS005G006082Y) = N3.frac (2069159039019216742521) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082P06AtanArgument = N3.frac (2069159039019216742521) (10636505815850000000000) := by simp only [q11EdgeS005G006082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2069159039019216742521 : Int) * 10636505815850000000000 = (2069159039019216742521 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P06U / q11EdgeS005G006082Y) = q11EdgeS005G006082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082P06LogK : Int := 1
def q11EdgeS005G006082P06LogDown : Rat := ((185992723443 : Rat) / 274877906944)
def q11EdgeS005G006082P06LogUp : Rat := ((743970893773 : Rat) / 1099511627776)
def q11EdgeS005G006082P06LogY : Rat := ((-88885183501 : Rat) / 460870630387)
theorem q11EdgeS005G006082P06LogK_exact : logRed q11EdgeS005G006082P06LogArgument = q11EdgeS005G006082P06LogK := by
  have hBridge1 : q11EdgeS005G006082P06LogArgument = N3.frac (117416675099365802625197794877831118409435441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (37595895078383752008253728203438219019934161 : Int) * 117416675099365802625197794877831118409435441 + (-50877591390651792602908037960035230129118760 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082P06LogArgument.num = (117416675099365802625197794877831118409435441 : Int) ∧ q11EdgeS005G006082P06LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (37595895078383752008253728203438219019934161) (-50877591390651792602908037960035230129118760) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117416675099365802625197794877831118409435441 := by decide +kernel
  have hInt6 : (117416675099365802625197794877831118409435441 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 117416675099365802625197794877831118409435441 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (117416675099365802625197794877831118409435441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (117416675099365802625197794877831118409435441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P06LogArgument / pow2z (1 : Int)) = N3.frac (117416675099365802625197794877831118409435441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (117416675099365802625197794877831118409435441 : Int) * 3 ≤ (4 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (173529637580269821716887849277490072050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 173529637580269821716887849277490072050000000 ≤ (117416675099365802625197794877831118409435441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117416675099365802625197794877831118409435441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G006082P06LogDown_exact : rdn (q11EdgeS005G006082P06LogArgument / pow2z q11EdgeS005G006082P06LogK) = q11EdgeS005G006082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P06LogArgument = N3.frac (117416675099365802625197794877831118409435441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117416675099365802625197794877831118409435441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (117416675099365802625197794877831118409435441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P06LogArgument / pow2z q11EdgeS005G006082P06LogK) = N3.frac (117416675099365802625197794877831118409435441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : (743970893772 : Int) * 173529637580269821716887849277490072050000000 ≤ (117416675099365802625197794877831118409435441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (117416675099365802625197794877831118409435441 : Int) * 1099511627776 < ((743970893772 : Int)+1) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082P06LogArgument / pow2z q11EdgeS005G006082P06LogK)) = N3.frac (743970893772) 1099511627776 := root129_rdn_cert (743970893772 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P06LogDown = N3.frac (185992723443) (274877906944) := by simp only [q11EdgeS005G006082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (743970893772 : Int) * 274877906944 = (185992723443 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082P06LogArgument / pow2z q11EdgeS005G006082P06LogK)) = q11EdgeS005G006082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P06LogUp_exact : rup (q11EdgeS005G006082P06LogArgument / pow2z q11EdgeS005G006082P06LogK) = q11EdgeS005G006082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P06LogArgument = N3.frac (117416675099365802625197794877831118409435441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117416675099365802625197794877831118409435441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (117416675099365802625197794877831118409435441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P06LogArgument / pow2z q11EdgeS005G006082P06LogK) = N3.frac (117416675099365802625197794877831118409435441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : ((743970893773 : Int)-1) * 173529637580269821716887849277490072050000000 < (117416675099365802625197794877831118409435441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (117416675099365802625197794877831118409435441 : Int) * 1099511627776 ≤ (743970893773 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082P06LogArgument / pow2z q11EdgeS005G006082P06LogK)) = N3.frac (743970893773) 1099511627776 := root129_rup_cert (743970893773 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P06LogUp = N3.frac (743970893773) (1099511627776) := by simp only [q11EdgeS005G006082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (743970893773 : Int) * 1099511627776 = (743970893773 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082P06LogArgument / pow2z q11EdgeS005G006082P06LogK)) = q11EdgeS005G006082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P06LogY_exact : logCoordinate q11EdgeS005G006082P06LogDown = q11EdgeS005G006082P06LogY := by
  have hBridge1 : q11EdgeS005G006082P06LogDown = N3.frac (185992723443) (274877906944) := by simp only [q11EdgeS005G006082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((185992723443 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-88885183501 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082P06LogDown - (1 : Rat)) = N3.frac (-88885183501) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((185992723443 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (460870630387 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P06LogDown + (1 : Rat)) = N3.frac (460870630387) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-88885183501 : Int) * 274877906944 * (460870630387 : Int) = (-88885183501 : Int) * 274877906944 * (460870630387 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082P06LogDown - (1 : Rat)) / (q11EdgeS005G006082P06LogDown + (1 : Rat))) = N3.frac (-88885183501) (460870630387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082P06LogDown = ((q11EdgeS005G006082P06LogDown - (1 : Rat)) / (q11EdgeS005G006082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082P06LogDown = N3.frac (-88885183501) (460870630387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-88885183501 : Int) * 460870630387 = (-88885183501 : Int) * 460870630387 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082P06LogDown = q11EdgeS005G006082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082P06LogH0 : Rat := ((1516935525033914525631327492824735480907401423297436899898262285144300558852383650897025908888992617898129125408506376652 : Rat) / 1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785)
def q11EdgeS005G006082P06LogH1 : Rat := ((2404692293438378330255338503488824921275823022570181854649471610326935504046414949393839168460867 : Rat) / 7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265)
def q11EdgeS005G006082P06LogH2 : Rat := ((6822294452570318564974087834530790676921128565311770862903206545634006112 : Rat) / 33203008525129844049744007427689824741475977344300289052048334641602205185)
def q11EdgeS005G006082P06LogH3 : Rat := ((4599481128611434421478028945137011823879237458015 : Rat) / 31264347311911718830291520663041661750345887159173)
def q11EdgeS005G006082P06LogH4 : Rat := ((2407524300100476429020468 : Rat) / 21027772057377766009207131)
def q11EdgeS005G006082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P06LogP1 : Rat := ((7900575846006442617001 : Rat) / 212401737953310767769769)
def q11EdgeS005G006082P06LogP2 : Rat := ((62419098698500416484526300623005821574234001 : Rat) / 45114498285586895859006523323292441198190313361)
def q11EdgeS005G006082P06LogP3 : Rat := ((493146823506864569245050779210303335644604258450335978558394851001 : Rat) / 9582397842750315743071863615494898915288882350447413867835017212583609)
def q11EdgeS005G006082P06LogP4 : Rat := ((3896143882333136387079757113386424193812239842166056759472637392838891807984329904468001 : Rat) / 2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321)
def q11EdgeS005G006082P06LogP5 : Rat := ((30781780249326944828000697133600518009864658817369652810363579277723071369029678949751495651887964249103085001 : Rat) / 432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849)
def q11EdgeS005G006082P06LogP6 : Rat := ((243193789534910633285832292038441953914017499847214364983570363198982539359935903927713361204155315455187391499204037580428990702001 : Rat) / 91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881)
theorem q11EdgeS005G006082P06LogH6_exact : hsum (q11EdgeS005G006082P06LogY ^ 2) 6 0 = q11EdgeS005G006082P06LogH6 := by
  have hBridge1 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge8 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082P06LogH5_exact : hsum (q11EdgeS005G006082P06LogY ^ 2) 5 1 = q11EdgeS005G006082P06LogH5 := by
  have hBridge1 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge8 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7900575846006442617001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 212401737953310767769769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH6)) = q11EdgeS005G006082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 5 0 q11EdgeS005G006082P06LogH6 q11EdgeS005G006082P06LogH5 q11EdgeS005G006082P06LogH6_exact hBridge32
theorem q11EdgeS005G006082P06LogH4_exact : hsum (q11EdgeS005G006082P06LogY ^ 2) 4 2 = q11EdgeS005G006082P06LogH4 := by
  have hBridge1 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge8 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P06LogH4 = N3.frac (2407524300100476429020468) (21027772057377766009207131) := by simp only [q11EdgeS005G006082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2336419117486418445467459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7900575846006442617001 : Int) * (1 : Int) * (2336419117486418445467459 : Int) = (7900575846006442617001 : Int) * 212401737953310767769769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH5) = N3.frac (7900575846006442617001) (2336419117486418445467459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2336419117486418445467459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21027772057377766009207131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2336419117486418445467459 + (7900575846006442617001 : Int) * 9) * (21027772057377766009207131 : Int) = (2407524300100476429020468 : Int) * 9 * 2336419117486418445467459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH5)) = N3.frac (2407524300100476429020468) (21027772057377766009207131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21027772057377766009207131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21027772057377766009207131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2407524300100476429020468 : Int) * 21027772057377766009207131 = (2407524300100476429020468 : Int) * 21027772057377766009207131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH5)) = q11EdgeS005G006082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 4 1 q11EdgeS005G006082P06LogH5 q11EdgeS005G006082P06LogH4 q11EdgeS005G006082P06LogH5_exact hBridge32
theorem q11EdgeS005G006082P06LogH3_exact : hsum (q11EdgeS005G006082P06LogY ^ 2) 3 3 = q11EdgeS005G006082P06LogH3 := by
  have hBridge1 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge8 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P06LogH3 = N3.frac (4599481128611434421478028945137011823879237458015) (31264347311911718830291520663041661750345887159173) := by simp only [q11EdgeS005G006082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P06LogH4 = N3.frac (2407524300100476429020468) (21027772057377766009207131) := by simp only [q11EdgeS005G006082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21027772057377766009207131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4466335330273102690041645809005951678620841022739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7900575846006442617001 : Int) * (2407524300100476429020468 : Int) * (4466335330273102690041645809005951678620841022739 : Int) = (19020828334047390205197590875865735036913776468 : Int) * 212401737953310767769769 * 21027772057377766009207131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH4) = N3.frac (19020828334047390205197590875865735036913776468) (4466335330273102690041645809005951678620841022739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4466335330273102690041645809005951678620841022739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31264347311911718830291520663041661750345887159173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4466335330273102690041645809005951678620841022739 + (19020828334047390205197590875865735036913776468 : Int) * 7) * (31264347311911718830291520663041661750345887159173 : Int) = (4599481128611434421478028945137011823879237458015 : Int) * 7 * 4466335330273102690041645809005951678620841022739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH4)) = N3.frac (4599481128611434421478028945137011823879237458015) (31264347311911718830291520663041661750345887159173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31264347311911718830291520663041661750345887159173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31264347311911718830291520663041661750345887159173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4599481128611434421478028945137011823879237458015 : Int) * 31264347311911718830291520663041661750345887159173 = (4599481128611434421478028945137011823879237458015 : Int) * 31264347311911718830291520663041661750345887159173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH4)) = q11EdgeS005G006082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 3 2 q11EdgeS005G006082P06LogH4 q11EdgeS005G006082P06LogH3 q11EdgeS005G006082P06LogH4_exact hBridge32
theorem q11EdgeS005G006082P06LogH2_exact : hsum (q11EdgeS005G006082P06LogY ^ 2) 2 4 = q11EdgeS005G006082P06LogH2 := by
  have hBridge1 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge8 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P06LogH2 = N3.frac (6822294452570318564974087834530790676921128565311770862903206545634006112) (33203008525129844049744007427689824741475977344300289052048334641602205185) := by simp only [q11EdgeS005G006082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P06LogH3 = N3.frac (4599481128611434421478028945137011823879237458015) (31264347311911718830291520663041661750345887159173) := by simp only [q11EdgeS005G006082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31264347311911718830291520663041661750345887159173 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6640601705025968809948801485537964948295195468860057810409666928320441037 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7900575846006442617001 : Int) * (4599481128611434421478028945137011823879237458015 : Int) * (6640601705025968809948801485537964948295195468860057810409666928320441037 : Int) = (36338549508869951005057269798565145725186619290342610498707923462713015 : Int) * 212401737953310767769769 * 31264347311911718830291520663041661750345887159173 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH3) = N3.frac (36338549508869951005057269798565145725186619290342610498707923462713015) (6640601705025968809948801485537964948295195468860057810409666928320441037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6640601705025968809948801485537964948295195468860057810409666928320441037 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33203008525129844049744007427689824741475977344300289052048334641602205185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6640601705025968809948801485537964948295195468860057810409666928320441037 + (36338549508869951005057269798565145725186619290342610498707923462713015 : Int) * 5) * (33203008525129844049744007427689824741475977344300289052048334641602205185 : Int) = (6822294452570318564974087834530790676921128565311770862903206545634006112 : Int) * 5 * 6640601705025968809948801485537964948295195468860057810409666928320441037 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH3)) = N3.frac (6822294452570318564974087834530790676921128565311770862903206545634006112) (33203008525129844049744007427689824741475977344300289052048334641602205185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33203008525129844049744007427689824741475977344300289052048334641602205185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33203008525129844049744007427689824741475977344300289052048334641602205185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6822294452570318564974087834530790676921128565311770862903206545634006112 : Int) * 33203008525129844049744007427689824741475977344300289052048334641602205185 = (6822294452570318564974087834530790676921128565311770862903206545634006112 : Int) * 33203008525129844049744007427689824741475977344300289052048334641602205185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH3)) = q11EdgeS005G006082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 2 3 q11EdgeS005G006082P06LogH3 q11EdgeS005G006082P06LogH2 q11EdgeS005G006082P06LogH3_exact hBridge32
theorem q11EdgeS005G006082P06LogH1_exact : hsum (q11EdgeS005G006082P06LogY ^ 2) 1 5 = q11EdgeS005G006082P06LogH1 := by
  have hBridge1 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge8 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P06LogH1 = N3.frac (2404692293438378330255338503488824921275823022570181854649471610326935504046414949393839168460867) (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265) := by simp only [q11EdgeS005G006082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P06LogH2 = N3.frac (6822294452570318564974087834530790676921128565311770862903206545634006112) (33203008525129844049744007427689824741475977344300289052048334641602205185) := by simp only [q11EdgeS005G006082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33203008525129844049744007427689824741475977344300289052048334641602205185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7900575846006442617001 : Int) * (6822294452570318564974087834530790676921128565311770862903206545634006112 : Int) * (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 : Int) = (53900054766320804901185617483911097546772273337035914700170635424211882083391886882100909110112 : Int) * 212401737953310767769769 * 33203008525129844049744007427689824741475977344300289052048334641602205185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH2) = N3.frac (53900054766320804901185617483911097546772273337035914700170635424211882083391886882100909110112) (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 + (53900054766320804901185617483911097546772273337035914700170635424211882083391886882100909110112 : Int) * 3) * (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 : Int) = (2404692293438378330255338503488824921275823022570181854649471610326935504046414949393839168460867 : Int) * 3 * 7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH2)) = N3.frac (2404692293438378330255338503488824921275823022570181854649471610326935504046414949393839168460867) (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2404692293438378330255338503488824921275823022570181854649471610326935504046414949393839168460867 : Int) * 7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 = (2404692293438378330255338503488824921275823022570181854649471610326935504046414949393839168460867 : Int) * 7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH2)) = q11EdgeS005G006082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 1 4 q11EdgeS005G006082P06LogH2 q11EdgeS005G006082P06LogH1 q11EdgeS005G006082P06LogH2_exact hBridge32
theorem q11EdgeS005G006082P06LogH0_exact : hsum (q11EdgeS005G006082P06LogY ^ 2) 0 6 = q11EdgeS005G006082P06LogH0 := by
  have hBridge1 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge8 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P06LogH0 = N3.frac (1516935525033914525631327492824735480907401423297436899898262285144300558852383650897025908888992617898129125408506376652) (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785) := by simp only [q11EdgeS005G006082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P06LogH1 = N3.frac (2404692293438378330255338503488824921275823022570181854649471610326935504046414949393839168460867) (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265) := by simp only [q11EdgeS005G006082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7900575846006442617001 : Int) * (2404692293438378330255338503488824921275823022570181854649471610326935504046414949393839168460867 : Int) * (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 : Int) = (18998453850617088636877018170193969940468205877140015704686576061544137203161300373920878012796716119289867684737399867 : Int) * 212401737953310767769769 * 7052376716016172576062458658014741471187152247699437819847902924708170865889069187535214778052265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH1) = N3.frac (18998453850617088636877018170193969940468205877140015704686576061544137203161300373920878012796716119289867684737399867) (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 + (18998453850617088636877018170193969940468205877140015704686576061544137203161300373920878012796716119289867684737399867 : Int) * 1) * (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 : Int) = (1516935525033914525631327492824735480907401423297436899898262285144300558852383650897025908888992617898129125408506376652 : Int) * 1 * 1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH1)) = N3.frac (1516935525033914525631327492824735480907401423297436899898262285144300558852383650897025908888992617898129125408506376652) (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1516935525033914525631327492824735480907401423297436899898262285144300558852383650897025908888992617898129125408506376652 : Int) * 1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 = (1516935525033914525631327492824735480907401423297436899898262285144300558852383650897025908888992617898129125408506376652 : Int) * 1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P06LogY ^ 2) * q11EdgeS005G006082P06LogH1)) = q11EdgeS005G006082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 0 5 q11EdgeS005G006082P06LogH1 q11EdgeS005G006082P06LogH0 q11EdgeS005G006082P06LogH1_exact hBridge32
theorem q11EdgeS005G006082P06LogP0_exact : (q11EdgeS005G006082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P06LogP0 := by
  have hBridge1 : q11EdgeS005G006082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082P06LogP1_exact : (q11EdgeS005G006082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P06LogP1 := by
  have hBridge1 : q11EdgeS005G006082P06LogP1 = N3.frac (7900575846006442617001) (212401737953310767769769) := by simp only [q11EdgeS005G006082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge10 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7900575846006442617001 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 1 * 212401737953310767769769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P06LogP0 * (q11EdgeS005G006082P06LogY ^ 2)) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7900575846006442617001 : Int) * 212401737953310767769769 = (7900575846006442617001 : Int) * 212401737953310767769769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P06LogP0 * (q11EdgeS005G006082P06LogY ^ 2)) = q11EdgeS005G006082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 0 q11EdgeS005G006082P06LogP0 q11EdgeS005G006082P06LogP1 q11EdgeS005G006082P06LogP0_exact hBridge19
theorem q11EdgeS005G006082P06LogP2_exact : (q11EdgeS005G006082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P06LogP2 := by
  have hBridge1 : q11EdgeS005G006082P06LogP2 = N3.frac (62419098698500416484526300623005821574234001) (45114498285586895859006523323292441198190313361) := by simp only [q11EdgeS005G006082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P06LogP1 = N3.frac (7900575846006442617001) (212401737953310767769769) := by simp only [q11EdgeS005G006082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge10 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge9.trans hBridge8
  have hInt11 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45114498285586895859006523323292441198190313361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7900575846006442617001 : Int) * (7900575846006442617001 : Int) * (45114498285586895859006523323292441198190313361 : Int) = (62419098698500416484526300623005821574234001 : Int) * 212401737953310767769769 * 212401737953310767769769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P06LogP1 * (q11EdgeS005G006082P06LogY ^ 2)) = N3.frac (62419098698500416484526300623005821574234001) (45114498285586895859006523323292441198190313361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45114498285586895859006523323292441198190313361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45114498285586895859006523323292441198190313361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62419098698500416484526300623005821574234001 : Int) * 45114498285586895859006523323292441198190313361 = (62419098698500416484526300623005821574234001 : Int) * 45114498285586895859006523323292441198190313361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P06LogP1 * (q11EdgeS005G006082P06LogY ^ 2)) = q11EdgeS005G006082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 1 q11EdgeS005G006082P06LogP1 q11EdgeS005G006082P06LogP2 q11EdgeS005G006082P06LogP1_exact hBridge19
theorem q11EdgeS005G006082P06LogP3_exact : (q11EdgeS005G006082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P06LogP3 := by
  have hBridge1 : q11EdgeS005G006082P06LogP3 = N3.frac (493146823506864569245050779210303335644604258450335978558394851001) (9582397842750315743071863615494898915288882350447413867835017212583609) := by simp only [q11EdgeS005G006082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P06LogP2 = N3.frac (62419098698500416484526300623005821574234001) (45114498285586895859006523323292441198190313361) := by simp only [q11EdgeS005G006082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge10 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge9.trans hBridge8
  have hInt11 : (45114498285586895859006523323292441198190313361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9582397842750315743071863615494898915288882350447413867835017212583609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62419098698500416484526300623005821574234001 : Int) * (7900575846006442617001 : Int) * (9582397842750315743071863615494898915288882350447413867835017212583609 : Int) = (493146823506864569245050779210303335644604258450335978558394851001 : Int) * 45114498285586895859006523323292441198190313361 * 212401737953310767769769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P06LogP2 * (q11EdgeS005G006082P06LogY ^ 2)) = N3.frac (493146823506864569245050779210303335644604258450335978558394851001) (9582397842750315743071863615494898915288882350447413867835017212583609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9582397842750315743071863615494898915288882350447413867835017212583609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9582397842750315743071863615494898915288882350447413867835017212583609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (493146823506864569245050779210303335644604258450335978558394851001 : Int) * 9582397842750315743071863615494898915288882350447413867835017212583609 = (493146823506864569245050779210303335644604258450335978558394851001 : Int) * 9582397842750315743071863615494898915288882350447413867835017212583609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P06LogP2 * (q11EdgeS005G006082P06LogY ^ 2)) = q11EdgeS005G006082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 2 q11EdgeS005G006082P06LogP2 q11EdgeS005G006082P06LogP3 q11EdgeS005G006082P06LogP2_exact hBridge19
theorem q11EdgeS005G006082P06LogP4_exact : (q11EdgeS005G006082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P06LogP4 := by
  have hBridge1 : q11EdgeS005G006082P06LogP4 = N3.frac (3896143882333136387079757113386424193812239842166056759472637392838891807984329904468001) (2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321) := by simp only [q11EdgeS005G006082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P06LogP3 = N3.frac (493146823506864569245050779210303335644604258450335978558394851001) (9582397842750315743071863615494898915288882350447413867835017212583609) := by simp only [q11EdgeS005G006082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge10 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge9.trans hBridge8
  have hInt11 : (9582397842750315743071863615494898915288882350447413867835017212583609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (493146823506864569245050779210303335644604258450335978558394851001 : Int) * (7900575846006442617001 : Int) * (2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321 : Int) = (3896143882333136387079757113386424193812239842166056759472637392838891807984329904468001 : Int) * 9582397842750315743071863615494898915288882350447413867835017212583609 * 212401737953310767769769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P06LogP3 * (q11EdgeS005G006082P06LogY ^ 2)) = N3.frac (3896143882333136387079757113386424193812239842166056759472637392838891807984329904468001) (2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3896143882333136387079757113386424193812239842166056759472637392838891807984329904468001 : Int) * 2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321 = (3896143882333136387079757113386424193812239842166056759472637392838891807984329904468001 : Int) * 2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P06LogP3 * (q11EdgeS005G006082P06LogY ^ 2)) = q11EdgeS005G006082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 3 q11EdgeS005G006082P06LogP3 q11EdgeS005G006082P06LogP4 q11EdgeS005G006082P06LogP3_exact hBridge19
theorem q11EdgeS005G006082P06LogP5_exact : (q11EdgeS005G006082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P06LogP5 := by
  have hBridge1 : q11EdgeS005G006082P06LogP5 = N3.frac (30781780249326944828000697133600518009864658817369652810363579277723071369029678949751495651887964249103085001) (432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849) := by simp only [q11EdgeS005G006082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P06LogP4 = N3.frac (3896143882333136387079757113386424193812239842166056759472637392838891807984329904468001) (2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321) := by simp only [q11EdgeS005G006082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge10 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge9.trans hBridge8
  have hInt11 : (2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3896143882333136387079757113386424193812239842166056759472637392838891807984329904468001 : Int) * (7900575846006442617001 : Int) * (432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849 : Int) = (30781780249326944828000697133600518009864658817369652810363579277723071369029678949751495651887964249103085001 : Int) * 2035317955560222965674591243294297682882295020981078735886840670911449023344608712131375116321 * 212401737953310767769769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P06LogP4 * (q11EdgeS005G006082P06LogY ^ 2)) = N3.frac (30781780249326944828000697133600518009864658817369652810363579277723071369029678949751495651887964249103085001) (432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30781780249326944828000697133600518009864658817369652810363579277723071369029678949751495651887964249103085001 : Int) * 432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849 = (30781780249326944828000697133600518009864658817369652810363579277723071369029678949751495651887964249103085001 : Int) * 432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P06LogP4 * (q11EdgeS005G006082P06LogY ^ 2)) = q11EdgeS005G006082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 4 q11EdgeS005G006082P06LogP4 q11EdgeS005G006082P06LogP5 q11EdgeS005G006082P06LogP4_exact hBridge19
theorem q11EdgeS005G006082P06LogP6_exact : (q11EdgeS005G006082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P06LogP6 := by
  have hBridge1 : q11EdgeS005G006082P06LogP6 = N3.frac (243193789534910633285832292038441953914017499847214364983570363198982539359935903927713361204155315455187391499204037580428990702001) (91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881) := by simp only [q11EdgeS005G006082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P06LogP5 = N3.frac (30781780249326944828000697133600518009864658817369652810363579277723071369029678949751495651887964249103085001) (432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849) := by simp only [q11EdgeS005G006082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge10 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge9.trans hBridge8
  have hInt11 : (432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30781780249326944828000697133600518009864658817369652810363579277723071369029678949751495651887964249103085001 : Int) * (7900575846006442617001 : Int) * (91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881 : Int) = (243193789534910633285832292038441953914017499847214364983570363198982539359935903927713361204155315455187391499204037580428990702001 : Int) * 432305071048570688887287294272594952660009586557084237862503812145095648383613953974922086832956970210343220122299849 * 212401737953310767769769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P06LogP5 * (q11EdgeS005G006082P06LogY ^ 2)) = N3.frac (243193789534910633285832292038441953914017499847214364983570363198982539359935903927713361204155315455187391499204037580428990702001) (91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (243193789534910633285832292038441953914017499847214364983570363198982539359935903927713361204155315455187391499204037580428990702001 : Int) * 91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881 = (243193789534910633285832292038441953914017499847214364983570363198982539359935903927713361204155315455187391499204037580428990702001 : Int) * 91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P06LogP5 * (q11EdgeS005G006082P06LogY ^ 2)) = q11EdgeS005G006082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06LogY ^ 2) 5 q11EdgeS005G006082P06LogP5 q11EdgeS005G006082P06LogP6 q11EdgeS005G006082P06LogP5_exact hBridge19
def q11EdgeS005G006082P06LogPositive : QI := ⟨((332632731485 : Rat) / 1099511627776), ((332632733821 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082P06LogPositive_exact : logPos q11EdgeS005G006082P06LogArgument q11EdgeS005G006082P06LogK = q11EdgeS005G006082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082P06LogArgument q11EdgeS005G006082P06LogK q11EdgeS005G006082P06LogDown q11EdgeS005G006082P06LogUp q11EdgeS005G006082P06LogY q11EdgeS005G006082P06LogH0 q11EdgeS005G006082P06LogP6 q11EdgeS005G006082P06LogPositive
    q11EdgeS005G006082P06LogDown_exact q11EdgeS005G006082P06LogUp_exact q11EdgeS005G006082P06LogY_exact q11EdgeS005G006082P06LogH0_exact q11EdgeS005G006082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P06LogDown = N3.frac (185992723443) (274877906944) := by simp only [q11EdgeS005G006082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P06LogUp = N3.frac (743970893773) (1099511627776) := by simp only [q11EdgeS005G006082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P06LogY = N3.frac (-88885183501) (460870630387) := by simp only [q11EdgeS005G006082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082P06LogH0 = N3.frac (1516935525033914525631327492824735480907401423297436899898262285144300558852383650897025908888992617898129125408506376652) (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785) := by simp only [q11EdgeS005G006082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P06LogP6 = N3.frac (243193789534910633285832292038441953914017499847214364983570363198982539359935903927713361204155315455187391499204037580428990702001) (91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881) := by simp only [q11EdgeS005G006082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (185992723443 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (460870630387 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-88885183501 : Int) * 1 < (0 : Int) * 460870630387 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G006082P06LogY) = N3.frac (88885183501) (460870630387) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88885183501) (460870630387))
  have hInt18 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-88885183501 : Int) * (1516935525033914525631327492824735480907401423297436899898262285144300558852383650897025908888992617898129125408506376652 : Int) * (690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 : Int) = (-134833092501825271859089912073952874052239857498861255350425611446078741437890970781234471166749415880909584236527730875041642018652 : Int) * 460870630387 * 1497937071183297436994450474654541510966933217420296884193575709082756421649222350523105030876195901778839257723768976785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0) = N3.frac (-134833092501825271859089912073952874052239857498861255350425611446078741437890970781234471166749415880909584236527730875041642018652) (690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-134833092501825271859089912073952874052239857498861255350425611446078741437890970781234471166749415880909584236527730875041642018652 : Int) * (690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 : Int) = (-269666185003650543718179824147905748104479714997722510700851222892157482875781941562468942333498831761819168473055461750083284037304 : Int) * 1 * 690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) = N3.frac (-269666185003650543718179824147905748104479714997722510700851222892157482875781941562468942333498831761819168473055461750083284037304) (690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42318223598440436568796473827275948918959977313340410511549040108193798726663427980326905057155324562243720564000225520675975998964432623253716929938947 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88885183501 : Int) * (243193789534910633285832292038441953914017499847214364983570363198982539359935903927713361204155315455187391499204037580428990702001 : Int) * (42318223598440436568796473827275948918959977313340410511549040108193798726663427980326905057155324562243720564000225520675975998964432623253716929938947 : Int) = (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501 : Int) * 460870630387 * 91822348416745904879023878434374757108859261246940115079546760383514138139467590981774966539326692420222765328686740872322906064496815464881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) = N3.frac (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501) (42318223598440436568796473827275948918959977313340410511549040108193798726663427980326905057155324562243720564000225520675975998964432623253716929938947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (460870630387 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-88885183501 : Int) * (-88885183501 : Int) * (212401737953310767769769 : Int) = (7900575846006442617001 : Int) * 460870630387 * 460870630387 := by decide +kernel
  have hBridge37 : (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) = N3.frac (7900575846006442617001) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G006082P06LogY ^ 2) = (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogY) := pow_two q11EdgeS005G006082P06LogY
  have hBridge39 : (q11EdgeS005G006082P06LogY ^ 2) = N3.frac (7900575846006442617001) (212401737953310767769769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 212401737953310767769769 - (7900575846006442617001 : Int) * 1) * (212401737953310767769769 : Int) = (204501162107304325152768 : Int) * 1 * 212401737953310767769769 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2)) = N3.frac (204501162107304325152768) (212401737953310767769769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (42318223598440436568796473827275948918959977313340410511549040108193798726663427980326905057155324562243720564000225520675975998964432623253716929938947 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (212401737953310767769769 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (40744138854928445321945984643175428310894857050040637742359688035830448888542066368015109490373068360380450205770318980036848439701011124479132784656384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (204501162107304325152768 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501 : Int) * 212401737953310767769769 * (40744138854928445321945984643175428310894857050040637742359688035830448888542066368015109490373068360380450205770318980036848439701011124479132784656384 : Int) = (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501 : Int) * 42318223598440436568796473827275948918959977313340410511549040108193798726663427980326905057155324562243720564000225520675975998964432623253716929938947 * (204501162107304325152768 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))) = N3.frac (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501) (40744138854928445321945984643175428310894857050040637742359688035830448888542066368015109490373068360380450205770318980036848439701011124479132784656384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (40744138854928445321945984643175428310894857050040637742359688035830448888542066368015109490373068360380450205770318980036848439701011124479132784656384 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (20372069427464222660972992321587714155447428525020318871179844017915224444271033184007554745186534180190225102885159490018424219850505562239566392328192 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501 : Int) * (20372069427464222660972992321587714155447428525020318871179844017915224444271033184007554745186534180190225102885159490018424219850505562239566392328192 : Int) = (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501 : Int) * 1 * 40744138854928445321945984643175428310894857050040637742359688035830448888542066368015109490373068360380450205770318980036848439701011124479132784656384 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2)))) = N3.frac (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501) (20372069427464222660972992321587714155447428525020318871179844017915224444271033184007554745186534180190225102885159490018424219850505562239566392328192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G006082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G006082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G006082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((743970893773 : Int) * 274877906944 - (185992723443 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G006082P06LogUp - q11EdgeS005G006082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (743970893772 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (185992723443 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (743970893772 : Int) = (1 : Int) * 1099511627776 * (185992723443 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P06LogUp - q11EdgeS005G006082P06LogDown) / q11EdgeS005G006082P06LogDown) = N3.frac (1) (743970893772) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (20372069427464222660972992321587714155447428525020318871179844017915224444271033184007554745186534180190225102885159490018424219850505562239566392328192 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-269666185003650543718179824147905748104479714997722510700851222892157482875781941562468942333498831761819168473055461750083284037304 : Int) * 20372069427464222660972992321587714155447428525020318871179844017915224444271033184007554745186534180190225102885159490018424219850505562239566392328192 - (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501 : Int) * 690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795) * (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 : Int) = (-9191174727348497995299755114027714729089663081827945969523455500911155181416507151001625671757662849556402932904085193287707011080636774547440801217896567 : Int) * 690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 * 20372069427464222660972992321587714155447428525020318871179844017915224444271033184007554745186534180190225102885159490018424219850505562239566392328192 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))))) = N3.frac (-9191174727348497995299755114027714729089663081827945969523455500911155181416507151001625671757662849556402932904085193287707011080636774547440801217896567) (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G006082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-9191174727348497995299755114027714729089663081827945969523455500911155181416507151001625671757662849556402932904085193287707011080636774547440801217896567 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760) * (2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 : Int) = (678863367440378324433748872447548915702435722947646872908669656914931151728590817416862110788707688283346891207495272436793165574261818519669499783309821686929691938617 : Int) * 23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))))) + ((q11EdgeS005G006082P06LogK : Rat) * L2.lo)) = N3.frac (678863367440378324433748872447548915702435722947646872908669656914931151728590817416862110788707688283346891207495272436793165574261818519669499783309821686929691938617) (2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (20372069427464222660972992321587714155447428525020318871179844017915224444271033184007554745186534180190225102885159490018424219850505562239566392328192 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-269666185003650543718179824147905748104479714997722510700851222892157482875781941562468942333498831761819168473055461750083284037304 : Int) * 20372069427464222660972992321587714155447428525020318871179844017915224444271033184007554745186534180190225102885159490018424219850505562239566392328192 + (21616324609114105085247321861348334419784430650044888295247840583086780387502857908213108749960839537938872635748278375776530884847581692885501 : Int) * 690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795) * (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 : Int) = (-9191174677414788148246172367106401229375010572125911167919763538888643434486044455870023903785381637146863600265289404709183963036850430549527090652389257 : Int) * 690355202276302781812953804874689912211789985824622354946985173180580473597049478873913294788523504205319583364296567044456918565795 * 20372069427464222660972992321587714155447428525020318871179844017915224444271033184007554745186534180190225102885159490018424219850505562239566392328192 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))))) = N3.frac (-9191174677414788148246172367106401229375010572125911167919763538888643434486044455870023903785381637146863600265289404709183963036850430549527090652389257) (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (743970893772 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-9191174677414788148246172367106401229375010572125911167919763538888643434486044455870023903785381637146863600265289404709183963036850430549527090652389257 : Int) * 743970893772 + (1 : Int) * 23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760) * (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 : Int) = (-9191174677383160916071237058267142987443324614247609845095901601757466846404897901881805034517570431721196232940604966524885302668839616220769493327159177 : Int) * 23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 * 743970893772 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))))) + ((q11EdgeS005G006082P06LogUp - q11EdgeS005G006082P06LogDown) / q11EdgeS005G006082P06LogDown)) = N3.frac (-9191174677383160916071237058267142987443324614247609845095901601757466846404897901881805034517570431721196232940604966524885302668839616220769493327159177) (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G006082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-9191174677383160916071237058267142987443324614247609845095901601757466846404897901881805034517570431721196232940604966524885302668839616220769493327159177 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760) * (2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 : Int) = (678863372205444192740104138632288306916783779141167412600317728118171241460553209171061398343756197992012302746017103352333996034393417711110328856706954934723528454343 : Int) * 23529740188721177173423806131433809849541779946398468296212719840692084233133043327528725730690446978119709993832359210971279973927333924386699183139061760 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))))) + ((q11EdgeS005G006082P06LogUp - q11EdgeS005G006082P06LogDown) / q11EdgeS005G006082P06LogDown)) + ((q11EdgeS005G006082P06LogK : Rat) * L2.hi)) = N3.frac (678863372205444192740104138632288306916783779141167412600317728118171241460553209171061398343756197992012302746017103352333996034393417711110328856706954934723528454343) (2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (332632731485 : Int) * 2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 ≤ (678863367440378324433748872447548915702435722947646872908669656914931151728590817416862110788707688283346891207495272436793165574261818519669499783309821686929691938617 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (678863367440378324433748872447548915702435722947646872908669656914931151728590817416862110788707688283346891207495272436793165574261818519669499783309821686929691938617 : Int) * 1099511627776 < ((332632731485 : Int)+1) * 2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))))) + ((q11EdgeS005G006082P06LogK : Rat) * L2.lo))) = N3.frac (332632731485) 1099511627776 := root129_rdn_cert (332632731485 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((332632733821 : Int)-1) * 2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 < (678863372205444192740104138632288306916783779141167412600317728118171241460553209171061398343756197992012302746017103352333996034393417711110328856706954934723528454343 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (678863372205444192740104138632288306916783779141167412600317728118171241460553209171061398343756197992012302746017103352333996034393417711110328856706954934723528454343 : Int) * 1099511627776 ≤ (332632733821 : Int) * 2243970888969533650724773991721516594843080515518042401906272872990806983292869885208962033337635705768557547934757157418373105423673050345106046976000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))))) + ((q11EdgeS005G006082P06LogUp - q11EdgeS005G006082P06LogDown) / q11EdgeS005G006082P06LogDown)) + ((q11EdgeS005G006082P06LogK : Rat) * L2.hi))) = N3.frac (332632733821) 1099511627776 := root129_rup_cert (332632733821 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G006082P06LogPositive.lo = N3.frac (332632731485) (1099511627776) := by simp only [q11EdgeS005G006082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G006082P06LogPositive.hi = N3.frac (332632733821) (1099511627776) := by simp only [q11EdgeS005G006082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (332632731485 : Int) * 1099511627776 = (332632731485 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))))) + ((q11EdgeS005G006082P06LogK : Rat) * L2.lo))) = q11EdgeS005G006082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (332632733821 : Int) * 1099511627776 = (332632733821 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G006082P06LogY * q11EdgeS005G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P06LogY) * q11EdgeS005G006082P06LogP6) / ((1 : Rat) - (q11EdgeS005G006082P06LogY ^ 2))))) + ((q11EdgeS005G006082P06LogUp - q11EdgeS005G006082P06LogDown) / q11EdgeS005G006082P06LogDown)) + ((q11EdgeS005G006082P06LogK : Rat) * L2.hi))) = q11EdgeS005G006082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G006082P06LogValue : QI := ⟨((332632731485 : Rat) / 1099511627776), ((332632733821 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082P06LogValue_exact : logI q11EdgeS005G006082P06LogArgument = q11EdgeS005G006082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082P06LogArgument q11EdgeS005G006082P06LogK q11EdgeS005G006082P06LogPositive q11EdgeS005G006082P06LogValue q11EdgeS005G006082P06LogK_exact q11EdgeS005G006082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P06LogArgument = N3.frac (117416675099365802625197794877831118409435441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (117416675099365802625197794877831118409435441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P06LogPositive.lo = N3.frac (332632731485) (1099511627776) := by simp only [q11EdgeS005G006082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082P06LogPositive.hi = N3.frac (332632733821) (1099511627776) := by simp only [q11EdgeS005G006082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082P06LogValue.lo = N3.frac (332632731485) (1099511627776) := by simp only [q11EdgeS005G006082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082P06LogValue.hi = N3.frac (332632733821) (1099511627776) := by simp only [q11EdgeS005G006082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (332632731485 : Int) * 1099511627776 = (332632731485 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P06LogPositive.lo = q11EdgeS005G006082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (332632733821 : Int) * 1099511627776 = (332632733821 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082P06LogPositive.hi = q11EdgeS005G006082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082P06AtanMagnitude : Rat := ((2069159039019216742521 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P06AtanReduced : Rat := ((2069159039019216742521 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P06AtanRatio : Rat := ((-2359869659773133029916 : Rat) / 44615182302419216742521)
def q11EdgeS005G006082P06AtanDown : Rat := ((-58157425277 : Rat) / 1099511627776)
def q11EdgeS005G006082P06AtanUp : Rat := ((-14539356319 : Rat) / 274877906944)
def q11EdgeS005G006082P06AtanIndex : Nat := 1
theorem q11EdgeS005G006082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082P06AtanArgument = q11EdgeS005G006082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082P06AtanArgument = N3.frac (2069159039019216742521) (10636505815850000000000) := by simp only [q11EdgeS005G006082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (2069159039019216742521 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P06AtanMagnitude = N3.frac (2069159039019216742521) (10636505815850000000000) := by simp only [q11EdgeS005G006082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2069159039019216742521 : Int) * 10636505815850000000000 = (2069159039019216742521 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P06AtanArgument = q11EdgeS005G006082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082P06AtanMagnitude = q11EdgeS005G006082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G006082P06AtanMagnitude = N3.frac (2069159039019216742521) (10636505815850000000000) := by simp only [q11EdgeS005G006082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2069159039019216742521 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P06AtanReduced = N3.frac (2069159039019216742521) (10636505815850000000000) := by simp only [q11EdgeS005G006082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2069159039019216742521 : Int) * 10636505815850000000000 = (2069159039019216742521 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P06AtanMagnitude = q11EdgeS005G006082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P06AtanIndex_exact : atIdx q11EdgeS005G006082P06AtanReduced = q11EdgeS005G006082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G006082P06AtanReduced = N3.frac (2069159039019216742521) (10636505815850000000000) := by simp only [q11EdgeS005G006082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 10636505815850000000000 ≤ (2069159039019216742521 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2069159039019216742521 : Int) * 8 < (3 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G006082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G006082P06AtanIndex]
theorem q11EdgeS005G006082P06AtanRatio_exact : (q11EdgeS005G006082P06AtanReduced - (q11EdgeS005G006082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082P06AtanReduced * ((q11EdgeS005G006082P06AtanIndex : Rat) / 4)) = q11EdgeS005G006082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G006082P06AtanReduced = N3.frac (2069159039019216742521) (10636505815850000000000) := by simp only [q11EdgeS005G006082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G006082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G006082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2069159039019216742521 : Int) * 4 - (1 : Int) * 10636505815850000000000) * (10636505815850000000000 : Int) = (-589967414943283257479 : Int) * 10636505815850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082P06AtanReduced - ((q11EdgeS005G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-589967414943283257479) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2069159039019216742521 : Int) * (1 : Int) * (42546023263400000000000 : Int) = (2069159039019216742521 : Int) * 10636505815850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P06AtanReduced * ((q11EdgeS005G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2069159039019216742521) (42546023263400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 42546023263400000000000 + (2069159039019216742521 : Int) * 1) * (42546023263400000000000 : Int) = (44615182302419216742521 : Int) * 1 * 42546023263400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082P06AtanReduced * ((q11EdgeS005G006082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (44615182302419216742521) (42546023263400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44615182302419216742521 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44615182302419216742521 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-589967414943283257479 : Int) * 42546023263400000000000 * (44615182302419216742521 : Int) = (-2359869659773133029916 : Int) * 10636505815850000000000 * (44615182302419216742521 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082P06AtanReduced - ((q11EdgeS005G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P06AtanReduced * ((q11EdgeS005G006082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2359869659773133029916) (44615182302419216742521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082P06AtanRatio = N3.frac (-2359869659773133029916) (44615182302419216742521) := by simp only [q11EdgeS005G006082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (44615182302419216742521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (44615182302419216742521 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2359869659773133029916 : Int) * 44615182302419216742521 = (-2359869659773133029916 : Int) * 44615182302419216742521 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082P06AtanReduced - ((q11EdgeS005G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P06AtanReduced * ((q11EdgeS005G006082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082P06AtanDown_exact : rdn q11EdgeS005G006082P06AtanRatio = q11EdgeS005G006082P06AtanDown := by
  have hBridge1 : q11EdgeS005G006082P06AtanRatio = N3.frac (-2359869659773133029916) (44615182302419216742521) := by simp only [q11EdgeS005G006082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (44615182302419216742521 : Nat) := by decide +kernel
  have hInt3 : (-58157425277 : Int) * 44615182302419216742521 ≤ (-2359869659773133029916 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2359869659773133029916 : Int) * 1099511627776 < ((-58157425277 : Int)+1) * 44615182302419216742521 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082P06AtanRatio) = N3.frac (-58157425277) 1099511627776 := root129_rdn_cert (-58157425277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-58157425277 : Int) * 1099511627776 = (-58157425277 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082P06AtanRatio) = q11EdgeS005G006082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082P06AtanUp_exact : rup q11EdgeS005G006082P06AtanRatio = q11EdgeS005G006082P06AtanUp := by
  have hBridge1 : q11EdgeS005G006082P06AtanRatio = N3.frac (-2359869659773133029916) (44615182302419216742521) := by simp only [q11EdgeS005G006082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (44615182302419216742521 : Nat) := by decide +kernel
  have hInt3 : ((-58157425276 : Int)-1) * 44615182302419216742521 < (-2359869659773133029916 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2359869659773133029916 : Int) * 1099511627776 ≤ (-58157425276 : Int) * 44615182302419216742521 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082P06AtanRatio) = N3.frac (-58157425276) 1099511627776 := root129_rup_cert (-58157425276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P06AtanUp = N3.frac (-14539356319) (274877906944) := by simp only [q11EdgeS005G006082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-58157425276 : Int) * 274877906944 = (-14539356319 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082P06AtanRatio) = q11EdgeS005G006082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082P06AtanH0 : Rat := ((1277023641015180723472891482008401206329339484480920946032280947909761346646611417250851497768303466070439445065854482907979 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G006082P06AtanH1 : Rat := ((351847418411514938766136639166559654734302715504038547228703618842565866521845984382586520149022029 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G006082P06AtanH2 : Rat := ((174569062280953241184206335493568139837305566218118883957446641810686884059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G006082P06AtanH3 : Rat := ((144374534964854655777487940073645035939950012309999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G006082P06AtanH4 : Rat := ((13267743440727272375027375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G006082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P06AtanP1 : Rat := ((3382286114849838526729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G006082P06AtanP2 : Rat := ((11439859362706015092917654603724917247439441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G006082P06AtanP3 : Rat := ((38692877478315477539838839624938537912357191339373650487087318489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G006082P06AtanP4 : Rat := ((130870382238492473785353119138437313755378951261817506311426435010429021729070962392481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G006082P06AtanP5 : Rat := ((442641076690344023211730404484223318521913800177919704238685075782860825964568651797163099178354218107124649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G006082P06AtanP6 : Rat := ((1497138767551933108076189697025019408089275651183239066898228452965671392226037367619822988341431167624511323902885532804521243121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G006082P06AtanH6_exact : hsum (-q11EdgeS005G006082P06AtanDown ^ 2) 6 0 = q11EdgeS005G006082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge8 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (-3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082P06AtanH5_exact : hsum (-q11EdgeS005G006082P06AtanDown ^ 2) 5 1 = q11EdgeS005G006082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge8 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (-3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3382286114849838526729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH6)) = q11EdgeS005G006082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P06AtanDown ^ 2) 5 0 q11EdgeS005G006082P06AtanH6 q11EdgeS005G006082P06AtanH5 q11EdgeS005G006082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5822c0989d0c2c5 : q11EdgeS005G006082P06AtanH4 = N3.frac (13267743440727272375027375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanH4_exact : hsum (-q11EdgeS005G006082P06AtanDown ^ 2) 4 2 = q11EdgeS005G006082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge8 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (-3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P06AtanH4 = N3.frac (13267743440727272375027375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5822c0989d0c2c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3382286114849838526729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3382286114849838526729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH5) = N3.frac (-3382286114849838526729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3382286114849838526729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267743440727272375027375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH5)) = N3.frac (13267743440727272375027375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267743440727272375027375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267743440727272375027375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH5)) = q11EdgeS005G006082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P06AtanDown ^ 2) 4 1 q11EdgeS005G006082P06AtanH5 q11EdgeS005G006082P06AtanH4 q11EdgeS005G006082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_23ad197a1527f911 : q11EdgeS005G006082P06AtanH3 = N3.frac (144374534964854655777487940073645035939950012309999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanH3_exact : hsum (-q11EdgeS005G006082P06AtanDown ^ 2) 3 3 = q11EdgeS005G006082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge8 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (-3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P06AtanH3 = N3.frac (144374534964854655777487940073645035939950012309999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23ad197a1527f911
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P06AtanH4 = N3.frac (13267743440727272375027375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5822c0989d0c2c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3382286114849838526729 : Int) * (13267743440727272375027375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-44875304414961874953836909323854715141044206375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH4) = N3.frac (-44875304414961874953836909323854715141044206375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-44875304414961874953836909323854715141044206375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144374534964854655777487940073645035939950012309999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH4)) = N3.frac (144374534964854655777487940073645035939950012309999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144374534964854655777487940073645035939950012309999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144374534964854655777487940073645035939950012309999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH4)) = q11EdgeS005G006082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P06AtanDown ^ 2) 3 2 q11EdgeS005G006082P06AtanH4 q11EdgeS005G006082P06AtanH3 q11EdgeS005G006082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c35b2d1c6c9aab98 : q11EdgeS005G006082P06AtanH2 = N3.frac (174569062280953241184206335493568139837305566218118883957446641810686884059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanH2_exact : hsum (-q11EdgeS005G006082P06AtanDown ^ 2) 2 4 = q11EdgeS005G006082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge8 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (-3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P06AtanH2 = N3.frac (174569062280953241184206335493568139837305566218118883957446641810686884059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c35b2d1c6c9aab98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P06AtanH3 = N3.frac (144374534964854655777487940073645035939950012309999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23ad197a1527f911
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3382286114849838526729 : Int) * (144374534964854655777487940073645035939950012309999 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-69759426421361488908023415996158645923067914513478579318474423456494753 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH3) = N3.frac (-69759426421361488908023415996158645923067914513478579318474423456494753) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-69759426421361488908023415996158645923067914513478579318474423456494753 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174569062280953241184206335493568139837305566218118883957446641810686884059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH3)) = N3.frac (174569062280953241184206335493568139837305566218118883957446641810686884059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174569062280953241184206335493568139837305566218118883957446641810686884059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174569062280953241184206335493568139837305566218118883957446641810686884059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH3)) = q11EdgeS005G006082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P06AtanDown ^ 2) 2 3 q11EdgeS005G006082P06AtanH3 q11EdgeS005G006082P06AtanH2 q11EdgeS005G006082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5df539e91ff1c9ef : q11EdgeS005G006082P06AtanH1 = N3.frac (351847418411514938766136639166559654734302715504038547228703618842565866521845984382586520149022029) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanH1_exact : hsum (-q11EdgeS005G006082P06AtanDown ^ 2) 1 5 = q11EdgeS005G006082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge8 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (-3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P06AtanH1 = N3.frac (351847418411514938766136639166559654734302715504038547228703618842565866521845984382586520149022029) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5df539e91ff1c9ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P06AtanH2 = N3.frac (174569062280953241184206335493568139837305566218118883957446641810686884059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c35b2d1c6c9aab98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3382286114849838526729 : Int) * (174569062280953241184206335493568139837305566218118883957446641810686884059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-590442515435224829041942351416444175143530684809159812558246448100388231959706371202224195513011 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH2) = N3.frac (-590442515435224829041942351416444175143530684809159812558246448100388231959706371202224195513011) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-590442515435224829041942351416444175143530684809159812558246448100388231959706371202224195513011 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351847418411514938766136639166559654734302715504038547228703618842565866521845984382586520149022029 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH2)) = N3.frac (351847418411514938766136639166559654734302715504038547228703618842565866521845984382586520149022029) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351847418411514938766136639166559654734302715504038547228703618842565866521845984382586520149022029 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351847418411514938766136639166559654734302715504038547228703618842565866521845984382586520149022029 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH2)) = q11EdgeS005G006082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P06AtanDown ^ 2) 1 4 q11EdgeS005G006082P06AtanH2 q11EdgeS005G006082P06AtanH1 q11EdgeS005G006082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_294242089a12a465 : q11EdgeS005G006082P06AtanH0 = N3.frac (1277023641015180723472891482008401206329339484480920946032280947909761346646611417250851497768303466070439445065854482907979) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanH0_exact : hsum (-q11EdgeS005G006082P06AtanDown ^ 2) 0 6 = q11EdgeS005G006082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge8 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (-3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P06AtanH0 = N3.frac (1277023641015180723472891482008401206329339484480920946032280947909761346646611417250851497768303466070439445065854482907979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_294242089a12a465
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P06AtanH1 = N3.frac (351847418411514938766136639166559654734302715504038547228703618842565866521845984382586520149022029) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5df539e91ff1c9ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3382286114849838526729 : Int) * (351847418411514938766136639166559654734302715504038547228703618842565866521845984382586520149022029 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1190048637839028406788508133089671463864882969544692818895433577859226251724974090822952105364760490332625060655526313141 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH1) = N3.frac (-1190048637839028406788508133089671463864882969544692818895433577859226251724974090822952105364760490332625060655526313141) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1190048637839028406788508133089671463864882969544692818895433577859226251724974090822952105364760490332625060655526313141 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277023641015180723472891482008401206329339484480920946032280947909761346646611417250851497768303466070439445065854482907979 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH1)) = N3.frac (1277023641015180723472891482008401206329339484480920946032280947909761346646611417250851497768303466070439445065854482907979) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277023641015180723472891482008401206329339484480920946032280947909761346646611417250851497768303466070439445065854482907979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277023641015180723472891482008401206329339484480920946032280947909761346646611417250851497768303466070439445065854482907979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P06AtanDown ^ 2)) * q11EdgeS005G006082P06AtanH1)) = q11EdgeS005G006082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P06AtanDown ^ 2) 0 5 q11EdgeS005G006082P06AtanH1 q11EdgeS005G006082P06AtanH0 q11EdgeS005G006082P06AtanH1_exact hBridge33
theorem q11EdgeS005G006082P06AtanP0_exact : (q11EdgeS005G006082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G006082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_879de579f90fd141 : q11EdgeS005G006082P06AtanP1 = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanP1_exact : (q11EdgeS005G006082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G006082P06AtanP1 = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_879de579f90fd141
  have hBridge2 : q11EdgeS005G006082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge10 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3382286114849838526729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P06AtanP0 * (q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3382286114849838526729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3382286114849838526729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P06AtanP0 * (q11EdgeS005G006082P06AtanDown ^ 2)) = q11EdgeS005G006082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06AtanDown ^ 2) 0 q11EdgeS005G006082P06AtanP0 q11EdgeS005G006082P06AtanP1 q11EdgeS005G006082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ddac467a4d2cfcd5 : q11EdgeS005G006082P06AtanP2 = N3.frac (11439859362706015092917654603724917247439441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanP2_exact : (q11EdgeS005G006082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G006082P06AtanP2 = N3.frac (11439859362706015092917654603724917247439441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ddac467a4d2cfcd5
  have hBridge2 : q11EdgeS005G006082P06AtanP1 = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_879de579f90fd141
  have hBridge3 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge10 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3382286114849838526729 : Int) * (3382286114849838526729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11439859362706015092917654603724917247439441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P06AtanP1 * (q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (11439859362706015092917654603724917247439441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11439859362706015092917654603724917247439441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11439859362706015092917654603724917247439441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P06AtanP1 * (q11EdgeS005G006082P06AtanDown ^ 2)) = q11EdgeS005G006082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06AtanDown ^ 2) 1 q11EdgeS005G006082P06AtanP1 q11EdgeS005G006082P06AtanP2 q11EdgeS005G006082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8b8f2151371cb80 : q11EdgeS005G006082P06AtanP3 = N3.frac (38692877478315477539838839624938537912357191339373650487087318489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanP3_exact : (q11EdgeS005G006082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G006082P06AtanP3 = N3.frac (38692877478315477539838839624938537912357191339373650487087318489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8b8f2151371cb80
  have hBridge2 : q11EdgeS005G006082P06AtanP2 = N3.frac (11439859362706015092917654603724917247439441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ddac467a4d2cfcd5
  have hBridge3 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge10 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11439859362706015092917654603724917247439441 : Int) * (3382286114849838526729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (38692877478315477539838839624938537912357191339373650487087318489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P06AtanP2 * (q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (38692877478315477539838839624938537912357191339373650487087318489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38692877478315477539838839624938537912357191339373650487087318489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (38692877478315477539838839624938537912357191339373650487087318489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P06AtanP2 * (q11EdgeS005G006082P06AtanDown ^ 2)) = q11EdgeS005G006082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06AtanDown ^ 2) 2 q11EdgeS005G006082P06AtanP2 q11EdgeS005G006082P06AtanP3 q11EdgeS005G006082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fcbb52ba0bd7392c : q11EdgeS005G006082P06AtanP4 = N3.frac (130870382238492473785353119138437313755378951261817506311426435010429021729070962392481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanP4_exact : (q11EdgeS005G006082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G006082P06AtanP4 = N3.frac (130870382238492473785353119138437313755378951261817506311426435010429021729070962392481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcbb52ba0bd7392c
  have hBridge2 : q11EdgeS005G006082P06AtanP3 = N3.frac (38692877478315477539838839624938537912357191339373650487087318489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8b8f2151371cb80
  have hBridge3 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge10 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38692877478315477539838839624938537912357191339373650487087318489 : Int) * (3382286114849838526729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (130870382238492473785353119138437313755378951261817506311426435010429021729070962392481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P06AtanP3 * (q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (130870382238492473785353119138437313755378951261817506311426435010429021729070962392481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130870382238492473785353119138437313755378951261817506311426435010429021729070962392481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (130870382238492473785353119138437313755378951261817506311426435010429021729070962392481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P06AtanP3 * (q11EdgeS005G006082P06AtanDown ^ 2)) = q11EdgeS005G006082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06AtanDown ^ 2) 3 q11EdgeS005G006082P06AtanP3 q11EdgeS005G006082P06AtanP4 q11EdgeS005G006082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e75442d67ae85a0 : q11EdgeS005G006082P06AtanP5 = N3.frac (442641076690344023211730404484223318521913800177919704238685075782860825964568651797163099178354218107124649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanP5_exact : (q11EdgeS005G006082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G006082P06AtanP5 = N3.frac (442641076690344023211730404484223318521913800177919704238685075782860825964568651797163099178354218107124649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e75442d67ae85a0
  have hBridge2 : q11EdgeS005G006082P06AtanP4 = N3.frac (130870382238492473785353119138437313755378951261817506311426435010429021729070962392481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcbb52ba0bd7392c
  have hBridge3 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge10 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130870382238492473785353119138437313755378951261817506311426435010429021729070962392481 : Int) * (3382286114849838526729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (442641076690344023211730404484223318521913800177919704238685075782860825964568651797163099178354218107124649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P06AtanP4 * (q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (442641076690344023211730404484223318521913800177919704238685075782860825964568651797163099178354218107124649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442641076690344023211730404484223318521913800177919704238685075782860825964568651797163099178354218107124649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (442641076690344023211730404484223318521913800177919704238685075782860825964568651797163099178354218107124649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P06AtanP4 * (q11EdgeS005G006082P06AtanDown ^ 2)) = q11EdgeS005G006082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06AtanDown ^ 2) 4 q11EdgeS005G006082P06AtanP4 q11EdgeS005G006082P06AtanP5 q11EdgeS005G006082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0e6ad40b93bb4ad1 : q11EdgeS005G006082P06AtanP6 = N3.frac (1497138767551933108076189697025019408089275651183239066898228452965671392226037367619822988341431167624511323902885532804521243121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanP6_exact : (q11EdgeS005G006082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G006082P06AtanP6 = N3.frac (1497138767551933108076189697025019408089275651183239066898228452965671392226037367619822988341431167624511323902885532804521243121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0e6ad40b93bb4ad1
  have hBridge2 : q11EdgeS005G006082P06AtanP5 = N3.frac (442641076690344023211730404484223318521913800177919704238685075782860825964568651797163099178354218107124649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e75442d67ae85a0
  have hBridge3 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-58157425277 : Int) * (-58157425277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3382286114849838526729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P06AtanDown ^ 2) = (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanDown) := pow_two q11EdgeS005G006082P06AtanDown
  have hBridge10 : (q11EdgeS005G006082P06AtanDown ^ 2) = N3.frac (3382286114849838526729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442641076690344023211730404484223318521913800177919704238685075782860825964568651797163099178354218107124649 : Int) * (3382286114849838526729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1497138767551933108076189697025019408089275651183239066898228452965671392226037367619822988341431167624511323902885532804521243121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P06AtanP5 * (q11EdgeS005G006082P06AtanDown ^ 2)) = N3.frac (1497138767551933108076189697025019408089275651183239066898228452965671392226037367619822988341431167624511323902885532804521243121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1497138767551933108076189697025019408089275651183239066898228452965671392226037367619822988341431167624511323902885532804521243121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1497138767551933108076189697025019408089275651183239066898228452965671392226037367619822988341431167624511323902885532804521243121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P06AtanP5 * (q11EdgeS005G006082P06AtanDown ^ 2)) = q11EdgeS005G006082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P06AtanDown ^ 2) 5 q11EdgeS005G006082P06AtanP5 q11EdgeS005G006082P06AtanP6 q11EdgeS005G006082P06AtanP5_exact hBridge19
def q11EdgeS005G006082P06AtanSeries : QI := ⟨((-1167204932126045037747223008829135223167854640327736612798891740908223136639715581849814825287429839280246930143792459467592012784955758035642002015136832383619 : Rat) / (6435 * 2 ^ 520)), ((-1167204932105956499626900955650786914649201762816507312578292803095149220323210151854430024394852037358994918760089931748060636779438265336502101776170163279229 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G006082P06AtanShifted : QI := ⟨((404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557 : Rat) / (613689422607421875 * 2 ^ 520)), ((404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G006082P06AtanPositive : QI := ⟨((404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557 : Rat) / (613689422607421875 * 2 ^ 520)), ((404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G006082P06AtanValue : QI := ⟨((13203350587 : Rat) / 68719476736), ((105626804697 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4571ec6e3ed1a4c1 : q11EdgeS005G006082P06AtanSeries.lo = N3.frac (-1167204932126045037747223008829135223167854640327736612798891740908223136639715581849814825287429839280246930143792459467592012784955758035642002015136832383619) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3cb13f99d6e45d1 : q11EdgeS005G006082P06AtanSeries.hi = N3.frac (-1167204932105956499626900955650786914649201762816507312578292803095149220323210151854430024394852037358994918760089931748060636779438265336502101776170163279229) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanSeries_exact : atser q11EdgeS005G006082P06AtanRatio = q11EdgeS005G006082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082P06AtanRatio q11EdgeS005G006082P06AtanDown q11EdgeS005G006082P06AtanUp q11EdgeS005G006082P06AtanH0 q11EdgeS005G006082P06AtanP6 q11EdgeS005G006082P06AtanSeries
    q11EdgeS005G006082P06AtanDown_exact q11EdgeS005G006082P06AtanUp_exact q11EdgeS005G006082P06AtanH0_exact q11EdgeS005G006082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P06AtanDown = N3.frac (-58157425277) (1099511627776) := by simp only [q11EdgeS005G006082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P06AtanUp = N3.frac (-14539356319) (274877906944) := by simp only [q11EdgeS005G006082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P06AtanH0 = N3.frac (1277023641015180723472891482008401206329339484480920946032280947909761346646611417250851497768303466070439445065854482907979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_294242089a12a465
  have hBridge7 : q11EdgeS005G006082P06AtanP6 = N3.frac (1497138767551933108076189697025019408089275651183239066898228452965671392226037367619822988341431167624511323902885532804521243121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0e6ad40b93bb4ad1
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-58157425277 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-58157425277 : Int) * (1277023641015180723472891482008401206329339484480920946032280947909761346646611417250851497768303466070439445065854482907979 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-74268406979302845348025486300033383043335220521464861051016528857932674856503198024021464746083641087051686844970778433876262359585183 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanH0) = N3.frac (-74268406979302845348025486300033383043335220521464861051016528857932674856503198024021464746083641087051686844970778433876262359585183) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G006082P06AtanDown) = N3.frac (58157425277) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-58157425277) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (58157425277 : Int) * (1497138767551933108076189697025019408089275651183239066898228452965671392226037367619822988341431167624511323902885532804521243121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (87069736003201421949843367527609835425426818028744742667960925417026343039522326901159634788433625294361378913522409378763276444568707769517 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G006082P06AtanDown) * q11EdgeS005G006082P06AtanP6) = N3.frac (87069736003201421949843367527609835425426818028744742667960925417026343039522326901159634788433625294361378913522409378763276444568707769517) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (87069736003201421949843367527609835425426818028744742667960925417026343039522326901159634788433625294361378913522409378763276444568707769517 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (87069736003201421949843367527609835425426818028744742667960925417026343039522326901159634788433625294361378913522409378763276444568707769517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G006082P06AtanDown) * q11EdgeS005G006082P06AtanP6) / (13 : Rat)) = N3.frac (87069736003201421949843367527609835425426818028744742667960925417026343039522326901159634788433625294361378913522409378763276444568707769517) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-74268406979302845348025486300033383043335220521464861051016528857932674856503198024021464746083641087051686844970778433876262359585183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (87069736003201421949843367527609835425426818028744742667960925417026343039522326901159634788433625294361378913522409378763276444568707769517 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1167204932126045037747223008829135223167854640327736612798891740908223136639715581849814825287429839280246930143792459467592012784955758035642002015136832383619 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanH0) - (((-q11EdgeS005G006082P06AtanDown) * q11EdgeS005G006082P06AtanP6) / (13 : Rat))) = N3.frac (-1167204932126045037747223008829135223167854640327736612798891740908223136639715581849814825287429839280246930143792459467592012784955758035642002015136832383619) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-74268406979302845348025486300033383043335220521464861051016528857932674856503198024021464746083641087051686844970778433876262359585183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (87069736003201421949843367527609835425426818028744742667960925417026343039522326901159634788433625294361378913522409378763276444568707769517 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1167204932126044951548184365659727492822920787993999541626341892450927895358399418993735216160326207132208489594503418049826888397770473059998321892116140561789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanH0) + (((-q11EdgeS005G006082P06AtanDown) * q11EdgeS005G006082P06AtanP6) / (13 : Rat))) = N3.frac (-1167204932126044951548184365659727492822920787993999541626341892450927895358399418993735216160326207132208489594503418049826888397770473059998321892116140561789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-14539356319 : Int) * 1099511627776 - (-58157425277 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G006082P06AtanUp - q11EdgeS005G006082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1167204932126044951548184365659727492822920787993999541626341892450927895358399418993735216160326207132208489594503418049826888397770473059998321892116140561789 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1167204932105956499626900955650786914649201762816507312578292803095149220323210151854430024394852037358994918760089931748060636779438265336502101776170163279229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanH0) + (((-q11EdgeS005G006082P06AtanDown) * q11EdgeS005G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P06AtanUp - q11EdgeS005G006082P06AtanDown)) = N3.frac (-1167204932105956499626900955650786914649201762816507312578292803095149220323210151854430024394852037358994918760089931748060636779438265336502101776170163279229) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G006082P06AtanSeries.lo = N3.frac (-1167204932126045037747223008829135223167854640327736612798891740908223136639715581849814825287429839280246930143792459467592012784955758035642002015136832383619) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4571ec6e3ed1a4c1
  have hBridge53 : q11EdgeS005G006082P06AtanSeries.hi = N3.frac (-1167204932105956499626900955650786914649201762816507312578292803095149220323210151854430024394852037358994918760089931748060636779438265336502101776170163279229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3cb13f99d6e45d1
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1167204932126045037747223008829135223167854640327736612798891740908223136639715581849814825287429839280246930143792459467592012784955758035642002015136832383619 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1167204932126045037747223008829135223167854640327736612798891740908223136639715581849814825287429839280246930143792459467592012784955758035642002015136832383619 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanH0) - (((-q11EdgeS005G006082P06AtanDown) * q11EdgeS005G006082P06AtanP6) / (13 : Rat))) = q11EdgeS005G006082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1167204932105956499626900955650786914649201762816507312578292803095149220323210151854430024394852037358994918760089931748060636779438265336502101776170163279229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1167204932105956499626900955650786914649201762816507312578292803095149220323210151854430024394852037358994918760089931748060636779438265336502101776170163279229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G006082P06AtanDown * q11EdgeS005G006082P06AtanH0) + (((-q11EdgeS005G006082P06AtanDown) * q11EdgeS005G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P06AtanUp - q11EdgeS005G006082P06AtanDown)) = q11EdgeS005G006082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b05908093e9dbbdf : q11EdgeS005G006082P06AtanShifted.lo = N3.frac (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc13b2725fa6d596 : q11EdgeS005G006082P06AtanShifted.hi = N3.frac (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanShifted_exact : atanS q11EdgeS005G006082P06AtanReduced = q11EdgeS005G006082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082P06AtanReduced q11EdgeS005G006082P06AtanRatio q11EdgeS005G006082P06AtanIndex q11EdgeS005G006082P06AtanSeries q11EdgeS005G006082P06AtanShifted
    q11EdgeS005G006082P06AtanIndex_exact q11EdgeS005G006082P06AtanRatio_exact q11EdgeS005G006082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P06AtanSeries.lo = N3.frac (-1167204932126045037747223008829135223167854640327736612798891740908223136639715581849814825287429839280246930143792459467592012784955758035642002015136832383619) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4571ec6e3ed1a4c1
  have hBridge9 : q11EdgeS005G006082P06AtanSeries.hi = N3.frac (-1167204932105956499626900955650786914649201762816507312578292803095149220323210151854430024394852037358994918760089931748060636779438265336502101776170163279229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3cb13f99d6e45d1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1167204932126045037747223008829135223167854640327736612798891740908223136639715581849814825287429839280246930143792459467592012784955758035642002015136832383619 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G006082P06AtanSeries.lo) = N3.frac (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1167204932105956499626900955650786914649201762816507312578292803095149220323210151854430024394852037358994918760089931748060636779438265336502101776170163279229 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G006082P06AtanSeries.hi) = N3.frac (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082P06AtanShifted.lo = N3.frac (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b05908093e9dbbdf
  have hBridge21 : q11EdgeS005G006082P06AtanShifted.hi = N3.frac (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc13b2725fa6d596
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G006082P06AtanSeries.lo) = q11EdgeS005G006082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G006082P06AtanSeries.hi) = q11EdgeS005G006082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a9276e6f457300bb : q11EdgeS005G006082P06AtanPositive.lo = N3.frac (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_567d2cfaf7edb725 : q11EdgeS005G006082P06AtanPositive.hi = N3.frac (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P06AtanPositive_exact : atanP q11EdgeS005G006082P06AtanMagnitude = q11EdgeS005G006082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082P06AtanMagnitude q11EdgeS005G006082P06AtanReduced q11EdgeS005G006082P06AtanShifted q11EdgeS005G006082P06AtanPositive
    q11EdgeS005G006082P06AtanReduced_exact q11EdgeS005G006082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P06AtanMagnitude = N3.frac (2069159039019216742521) (10636505815850000000000) := by simp only [q11EdgeS005G006082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2069159039019216742521 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P06AtanShifted.lo = N3.frac (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b05908093e9dbbdf
  have hBridge10 : q11EdgeS005G006082P06AtanShifted.hi = N3.frac (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc13b2725fa6d596
  have hBridge11 : q11EdgeS005G006082P06AtanPositive.lo = N3.frac (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9276e6f457300bb
  have hBridge12 : q11EdgeS005G006082P06AtanPositive.hi = N3.frac (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_567d2cfaf7edb725
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082P06AtanShifted.lo = q11EdgeS005G006082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082P06AtanShifted.hi = q11EdgeS005G006082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082P06AtanValue_exact : atanI q11EdgeS005G006082P06AtanArgument = q11EdgeS005G006082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082P06AtanArgument q11EdgeS005G006082P06AtanMagnitude q11EdgeS005G006082P06AtanPositive q11EdgeS005G006082P06AtanValue
    q11EdgeS005G006082P06AtanMagnitude_exact q11EdgeS005G006082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P06AtanArgument = N3.frac (2069159039019216742521) (10636505815850000000000) := by simp only [q11EdgeS005G006082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (2069159039019216742521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P06AtanPositive.lo = N3.frac (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9276e6f457300bb
  have hBridge10 : q11EdgeS005G006082P06AtanPositive.hi = N3.frac (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_567d2cfaf7edb725
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (211253609392 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1956020710530446889098849313184115280952868523246372993155315807868766351697482263953036492354784092897210152796834863521261665507924561461647719413755662702296448235294687232 rfl
  have hInt13 : (404716298626654767656176761887299188141183873175911668577889758195891034142546275487212287388772904841777251897018045706968570986990842084757086603839603979578654993658616557 : Int) * 1099511627776 < ((211253609392 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 150406145650720404254638256724444773498540633382339198877182187501095746288925812114347812056935232229385428439250042173169639079352688968169188090007793297703551764705312767 rfl
  have hBridge14 : (rdn q11EdgeS005G006082P06AtanPositive.lo) = N3.frac (211253609392) 1099511627776 := root129_rdn_cert (211253609392 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((211253609394 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1956029753786842961961012334342781642936423759321376135754650665489041967556283459018582221961423967050906768685841740051254516988834545060039145150280237932515220940541394943 rfl
  have hInt17 : (404716298628570559946339518437257301051889573969494400356390100943531270675325854874423492993110761002576343490890019486724189823329044753958821168787194398139056325755987219 : Int) * 1099511627776 ≤ (211253609394 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 150397102394324331392475235565778411514985397307336056277847329880820130430124617048802082450295358075688812550243165643176787598442705369777762353483218067484779059458605056 rfl
  have hBridge18 : (rup q11EdgeS005G006082P06AtanPositive.hi) = N3.frac (211253609394) 1099511627776 := root129_rup_cert (211253609394 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082P06AtanValue.lo = N3.frac (13203350587) (68719476736) := by simp only [q11EdgeS005G006082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082P06AtanValue.hi = N3.frac (105626804697) (549755813888) := by simp only [q11EdgeS005G006082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (211253609392 : Int) * 68719476736 = (13203350587 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082P06AtanPositive.lo) = q11EdgeS005G006082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (211253609394 : Int) * 549755813888 = (105626804697 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082P06AtanPositive.hi) = q11EdgeS005G006082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082P06 : EV := ⟨⟨((33932244635 : Rat) / 1099511627776), ((16966122449 : Rat) / 549755813888)⟩, ⟨((332632731485 : Rat) / 2199023255552), ((332632733821 : Rat) / 2199023255552)⟩, ⟨((13203350587 : Rat) / 68719476736), ((105626804697 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G006082P06AtU_exact : edge q11EdgeS005G006082P06U q11EdgeS005G006082Y = q11EdgeS005G006082P06 := by
  refine q11Edge082_exact q11EdgeS005G006082P06U q11EdgeS005G006082Y q11EdgeS005G006082P06LogArgument q11EdgeS005G006082P06AtanArgument q11EdgeS005G006082P06LogValue q11EdgeS005G006082P06AtanValue q11EdgeS005G006082P06
    q11EdgeS005G006082P06LogArgument_exact q11EdgeS005G006082P06AtanArgument_exact q11EdgeS005G006082P06LogValue_exact q11EdgeS005G006082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P06U = N3.frac (2069159039019216742521) (9314763485464078645000) := by simp only [q11EdgeS005G006082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (2069159039019216742521 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082P06LogValue.lo = N3.frac (332632731485) (1099511627776) := by simp only [q11EdgeS005G006082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082P06LogValue.hi = N3.frac (332632733821) (1099511627776) := by simp only [q11EdgeS005G006082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (332632731485 : Int) * (2199023255552 : Int) = (332632731485 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.lo) = N3.frac (332632731485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (332632733821 : Int) * (2199023255552 : Int) = (332632733821 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.hi) = N3.frac (332632733821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082P06AtanValue.lo = N3.frac (13203350587) (68719476736) := by simp only [q11EdgeS005G006082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082P06AtanValue.hi = N3.frac (105626804697) (549755813888) := by simp only [q11EdgeS005G006082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((332632731485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1866390524067 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1866390524067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2069159039019216742521 : Int) * (-1866390524067 : Int) * (20483381524502112851480060887040000 : Int) = (-3861858823213046037757629792752907 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.lo) - (1 : Rat))) = N3.frac (-3861858823213046037757629792752907) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1000165113501079729076174848 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (13203350587 : Int) * (1000165113501079729076174848 : Int) = (219433617667706267818671875 : Int) * 1862952697092815729 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082P06AtanValue.lo) = N3.frac (219433617667706267818671875) (1000165113501079729076174848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1000165113501079729076174848 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3861858823213046037757629792752907 : Int) * 1000165113501079729076174848 + (219433617667706267818671875 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (632141666621578327168770207247093 : Int) * 20483381524502112851480060887040000 * 1000165113501079729076174848 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P06AtanValue.lo)) = N3.frac (632141666621578327168770207247093) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((332632733821 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1866390521731 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1866390521731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2069159039019216742521 : Int) * (-1866390521731 : Int) * (20483381524502112851480060887040000 : Int) = (-3861858818379490522608739482223851 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.hi) - (1 : Rat))) = N3.frac (-3861858818379490522608739482223851) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (105626804697 : Int) * (8001320908008637832609398784 : Int) = (1755468941358269682886640625 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082P06AtanValue.hi) = N3.frac (1755468941358269682886640625) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3861858818379490522608739482223851 : Int) * 8001320908008637832609398784 + (1755468941358269682886640625 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (632141671497679865581060517776149 : Int) * 20483381524502112851480060887040000 * 8001320908008637832609398784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P06AtanValue.hi)) = N3.frac (632141671497679865581060517776149) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt79 : (33932244635 : Int) * 20483381524502112851480060887040000 ≤ (632141666621578327168770207247093 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (632141666621578327168770207247093 : Int) * 1099511627776 < ((33932244635 : Int)+1) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P06AtanValue.lo))) = N3.frac (33932244635) 1099511627776 := root129_rdn_cert (33932244635 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt83 : ((33932244898 : Int)-1) * 20483381524502112851480060887040000 < (632141671497679865581060517776149 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (632141671497679865581060517776149 : Int) * 1099511627776 ≤ (33932244898 : Int) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P06AtanValue.hi))) = N3.frac (33932244898) 1099511627776 := root129_rup_cert (33932244898 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082P06.g.lo = N3.frac (33932244635) (1099511627776) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (33932244635 : Int) * 1099511627776 = (33932244635 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P06AtanValue.lo))) = q11EdgeS005G006082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082P06.g.hi = N3.frac (16966122449) (549755813888) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (33932244898 : Int) * 549755813888 = (16966122449 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P06AtanValue.hi))) = q11EdgeS005G006082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082P06.l.lo = N3.frac (332632731485) (2199023255552) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (332632731485 : Int) * 2199023255552 = (332632731485 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.lo) = q11EdgeS005G006082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082P06.l.hi = N3.frac (332632733821) (2199023255552) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (332632733821 : Int) * 2199023255552 = (332632733821 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P06LogValue.hi) = q11EdgeS005G006082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082P06.a.lo = N3.frac (13203350587) (68719476736) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (13203350587 : Int) * 68719476736 = (13203350587 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082P06AtanValue.lo = q11EdgeS005G006082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082P06.a.hi = N3.frac (105626804697) (549755813888) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (105626804697 : Int) * 549755813888 = (105626804697 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082P06AtanValue.hi = q11EdgeS005G006082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082P06_exact : edge (q11EdgeS005G006082X - pinnedEdge 6) q11EdgeS005G006082Y = q11EdgeS005G006082P06 := by
  rw [q11EdgeS005G006082P06U_exact]
  exact q11EdgeS005G006082P06AtU_exact

end Li2Lean.P0.Q11Data
end
