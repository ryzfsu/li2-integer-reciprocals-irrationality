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

def q11EdgeS005G006082P02U : Rat := ((6726540781751256065021 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082P02LogArgument : Rat := ((158381606859173673189461573918032836979730441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082P02AtanArgument : Rat := ((6726540781751256065021 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082P02U_exact : q11EdgeS005G006082X - pinnedEdge 2 = q11EdgeS005G006082P02U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 32 - (16 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (6726540781751256065021 : Int) * 9314763485464078645000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - pinnedEdge 2) = N3.frac (6726540781751256065021) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082P02U = N3.frac (6726540781751256065021) (9314763485464078645000) := by simp only [q11EdgeS005G006082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6726540781751256065021 : Int) * 9314763485464078645000 = (6726540781751256065021 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - pinnedEdge 2) = q11EdgeS005G006082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082P02LogArgument_exact : q11EdgeS005G006082P02U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082P02LogArgument := by
  have hBridge1 : q11EdgeS005G006082P02U = N3.frac (6726540781751256065021) (9314763485464078645000) := by simp only [q11EdgeS005G006082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6726540781751256065021 : Int) * (6726540781751256065021 : Int) * (86764818790134910858443924638745036025000000 : Int) = (45246350888562799078239073918032836979730441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P02U * q11EdgeS005G006082P02U) = N3.frac (45246350888562799078239073918032836979730441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02U ^ 2) = (q11EdgeS005G006082P02U * q11EdgeS005G006082P02U) := pow_two q11EdgeS005G006082P02U
  have hBridge8 : (q11EdgeS005G006082P02U ^ 2) = N3.frac (45246350888562799078239073918032836979730441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((45246350888562799078239073918032836979730441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (158381606859173673189461573918032836979730441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082P02U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (158381606859173673189461573918032836979730441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082P02LogArgument = N3.frac (158381606859173673189461573918032836979730441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (158381606859173673189461573918032836979730441 : Int) * 86764818790134910858443924638745036025000000 = (158381606859173673189461573918032836979730441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082P02U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082P02AtanArgument_exact : q11EdgeS005G006082P02U / q11EdgeS005G006082Y = q11EdgeS005G006082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G006082P02U = N3.frac (6726540781751256065021) (9314763485464078645000) := by simp only [q11EdgeS005G006082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6726540781751256065021 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (6726540781751256065021 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P02U / q11EdgeS005G006082Y) = N3.frac (6726540781751256065021) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082P02AtanArgument = N3.frac (6726540781751256065021) (10636505815850000000000) := by simp only [q11EdgeS005G006082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6726540781751256065021 : Int) * 10636505815850000000000 = (6726540781751256065021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P02U / q11EdgeS005G006082Y) = q11EdgeS005G006082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082P02LogK : Int := 1
def q11EdgeS005G006082P02LogDown : Rat := ((1003531274517 : Rat) / 1099511627776)
def q11EdgeS005G006082P02LogUp : Rat := ((501765637259 : Rat) / 549755813888)
def q11EdgeS005G006082P02LogY : Rat := ((-95980353259 : Rat) / 2103042902293)
theorem q11EdgeS005G006082P02LogK_exact : logRed q11EdgeS005G006082P02LogArgument = q11EdgeS005G006082P02LogK := by
  have hBridge1 : q11EdgeS005G006082P02LogArgument = N3.frac (158381606859173673189461573918032836979730441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (13877711742145344845895038554480424118239161 : Int) * 158381606859173673189461573918032836979730441 + (-25332552017031470581614794651559162036421654 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082P02LogArgument.num = (158381606859173673189461573918032836979730441 : Int) ∧ q11EdgeS005G006082P02LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (13877711742145344845895038554480424118239161) (-25332552017031470581614794651559162036421654) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 158381606859173673189461573918032836979730441 := by decide +kernel
  have hInt6 : (158381606859173673189461573918032836979730441 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 158381606859173673189461573918032836979730441 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (158381606859173673189461573918032836979730441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (158381606859173673189461573918032836979730441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P02LogArgument / pow2z (1 : Int)) = N3.frac (158381606859173673189461573918032836979730441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (158381606859173673189461573918032836979730441 : Int) * 3 ≤ (4 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (173529637580269821716887849277490072050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 173529637580269821716887849277490072050000000 ≤ (158381606859173673189461573918032836979730441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 158381606859173673189461573918032836979730441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G006082P02LogDown_exact : rdn (q11EdgeS005G006082P02LogArgument / pow2z q11EdgeS005G006082P02LogK) = q11EdgeS005G006082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P02LogArgument = N3.frac (158381606859173673189461573918032836979730441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (158381606859173673189461573918032836979730441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (158381606859173673189461573918032836979730441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P02LogArgument / pow2z q11EdgeS005G006082P02LogK) = N3.frac (158381606859173673189461573918032836979730441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : (1003531274517 : Int) * 173529637580269821716887849277490072050000000 ≤ (158381606859173673189461573918032836979730441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (158381606859173673189461573918032836979730441 : Int) * 1099511627776 < ((1003531274517 : Int)+1) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082P02LogArgument / pow2z q11EdgeS005G006082P02LogK)) = N3.frac (1003531274517) 1099511627776 := root129_rdn_cert (1003531274517 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P02LogDown = N3.frac (1003531274517) (1099511627776) := by simp only [q11EdgeS005G006082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1003531274517 : Int) * 1099511627776 = (1003531274517 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082P02LogArgument / pow2z q11EdgeS005G006082P02LogK)) = q11EdgeS005G006082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P02LogUp_exact : rup (q11EdgeS005G006082P02LogArgument / pow2z q11EdgeS005G006082P02LogK) = q11EdgeS005G006082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P02LogArgument = N3.frac (158381606859173673189461573918032836979730441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (158381606859173673189461573918032836979730441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (158381606859173673189461573918032836979730441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P02LogArgument / pow2z q11EdgeS005G006082P02LogK) = N3.frac (158381606859173673189461573918032836979730441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : ((1003531274518 : Int)-1) * 173529637580269821716887849277490072050000000 < (158381606859173673189461573918032836979730441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (158381606859173673189461573918032836979730441 : Int) * 1099511627776 ≤ (1003531274518 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082P02LogArgument / pow2z q11EdgeS005G006082P02LogK)) = N3.frac (1003531274518) 1099511627776 := root129_rup_cert (1003531274518 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P02LogUp = N3.frac (501765637259) (549755813888) := by simp only [q11EdgeS005G006082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1003531274518 : Int) * 549755813888 = (501765637259 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082P02LogArgument / pow2z q11EdgeS005G006082P02LogK)) = q11EdgeS005G006082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P02LogY_exact : logCoordinate q11EdgeS005G006082P02LogDown = q11EdgeS005G006082P02LogY := by
  have hBridge1 : q11EdgeS005G006082P02LogDown = N3.frac (1003531274517) (1099511627776) := by simp only [q11EdgeS005G006082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1003531274517 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-95980353259 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082P02LogDown - (1 : Rat)) = N3.frac (-95980353259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1003531274517 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2103042902293 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P02LogDown + (1 : Rat)) = N3.frac (2103042902293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-95980353259 : Int) * 1099511627776 * (2103042902293 : Int) = (-95980353259 : Int) * 1099511627776 * (2103042902293 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082P02LogDown - (1 : Rat)) / (q11EdgeS005G006082P02LogDown + (1 : Rat))) = N3.frac (-95980353259) (2103042902293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082P02LogDown = ((q11EdgeS005G006082P02LogDown - (1 : Rat)) / (q11EdgeS005G006082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082P02LogDown = N3.frac (-95980353259) (2103042902293) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-95980353259 : Int) * 2103042902293 = (-95980353259 : Int) * 2103042902293 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082P02LogDown = q11EdgeS005G006082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082P02LogH0 : Rat := ((838278497662389862681415888425368839774951200598193518903077218764670096663541360586916936969683591904274270018616164254638356 : Rat) / 837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255)
def q11EdgeS005G006082P02LogH1 : Rat := ((63213847991901051751965726172865630749425312419131893332406393174823526540486278185516697002335760421 : Rat) / 189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495)
def q11EdgeS005G006082P02LogH2 : Rat := ((8577696842539950444710227770510792234005882561538925538044629537998312726176 : Rat) / 42824666890014586102754230755306088486267168645473059087418882890592136869255)
def q11EdgeS005G006082P02LogH3 : Rat := ((1939688199333647744236447512106935203643982894049855 : Rat) / 13555819090853541930466033694928330864967565573613093)
def q11EdgeS005G006082P02LogH4 : Rat := ((48733593991640114078526068 : Rat) / 437856155439611509721127051)
def q11EdgeS005G006082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P02LogP1 : Rat := ((9212228211722431921081 : Rat) / 4422789448884964744657849)
def q11EdgeS005G006082P02LogP2 : Rat := ((84865148624854675969340535512778784212208561 : Rat) / 19561066509168170173832660454442035880184077306801)
def q11EdgeS005G006082P02LogP3 : Rat := ((781797116353903394093901001261644515849171196762919754897064574441 : Rat) / 86514478565686032530816627788497148457105391202975876944280571496145731049)
def q11EdgeS005G006082P02LogP4 : Rat := ((7202093451118673499703622098132011330806050772094226144511031640791021772972121361690721 : Rat) / 382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601)
def q11EdgeS005G006082P02LogP5 : Rat := ((66347328473856815730564360096198018380310707139441436294181143581135829644142847106588142931512236210201989401 : Rat) / 1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249)
def q11EdgeS005G006082P02LogP6 : Rat := ((611206731139278761815694084302915089918002615637994722436035085009680218289788276430989879906574597776787088586009665745012430462481 : Rat) / 7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401)
theorem q11EdgeS005G006082P02LogH6_exact : hsum (q11EdgeS005G006082P02LogY ^ 2) 6 0 = q11EdgeS005G006082P02LogH6 := by
  have hBridge1 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge8 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082P02LogH5_exact : hsum (q11EdgeS005G006082P02LogY ^ 2) 5 1 = q11EdgeS005G006082P02LogH5 := by
  have hBridge1 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge8 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9212228211722431921081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4422789448884964744657849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH6)) = q11EdgeS005G006082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 5 0 q11EdgeS005G006082P02LogH6 q11EdgeS005G006082P02LogH5 q11EdgeS005G006082P02LogH6_exact hBridge32
theorem q11EdgeS005G006082P02LogH4_exact : hsum (q11EdgeS005G006082P02LogY ^ 2) 4 2 = q11EdgeS005G006082P02LogH4 := by
  have hBridge1 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge8 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P02LogH4 = N3.frac (48733593991640114078526068) (437856155439611509721127051) := by simp only [q11EdgeS005G006082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48650683937734612191236339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9212228211722431921081 : Int) * (1 : Int) * (48650683937734612191236339 : Int) = (9212228211722431921081 : Int) * 4422789448884964744657849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH5) = N3.frac (9212228211722431921081) (48650683937734612191236339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48650683937734612191236339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (437856155439611509721127051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48650683937734612191236339 + (9212228211722431921081 : Int) * 9) * (437856155439611509721127051 : Int) = (48733593991640114078526068 : Int) * 9 * 48650683937734612191236339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH5)) = N3.frac (48733593991640114078526068) (437856155439611509721127051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437856155439611509721127051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (437856155439611509721127051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48733593991640114078526068 : Int) * 437856155439611509721127051 = (48733593991640114078526068 : Int) * 437856155439611509721127051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH5)) = q11EdgeS005G006082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 4 1 q11EdgeS005G006082P02LogH5 q11EdgeS005G006082P02LogH4 q11EdgeS005G006082P02LogH5_exact hBridge32
theorem q11EdgeS005G006082P02LogH3_exact : hsum (q11EdgeS005G006082P02LogY ^ 2) 3 3 = q11EdgeS005G006082P02LogH3 := by
  have hBridge1 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge8 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P02LogH3 = N3.frac (1939688199333647744236447512106935203643982894049855) (13555819090853541930466033694928330864967565573613093) := by simp only [q11EdgeS005G006082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P02LogH4 = N3.frac (48733593991640114078526068) (437856155439611509721127051) := by simp only [q11EdgeS005G006082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (437856155439611509721127051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1936545584407648847209433384989761552138223653373299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9212228211722431921081 : Int) * (48733593991640114078526068 : Int) * (1936545584407648847209433384989761552138223653373299 : Int) = (448944989428413861002018159596235929394177239508 : Int) * 4422789448884964744657849 * 437856155439611509721127051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH4) = N3.frac (448944989428413861002018159596235929394177239508) (1936545584407648847209433384989761552138223653373299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1936545584407648847209433384989761552138223653373299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13555819090853541930466033694928330864967565573613093 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1936545584407648847209433384989761552138223653373299 + (448944989428413861002018159596235929394177239508 : Int) * 7) * (13555819090853541930466033694928330864967565573613093 : Int) = (1939688199333647744236447512106935203643982894049855 : Int) * 7 * 1936545584407648847209433384989761552138223653373299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH4)) = N3.frac (1939688199333647744236447512106935203643982894049855) (13555819090853541930466033694928330864967565573613093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13555819090853541930466033694928330864967565573613093 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13555819090853541930466033694928330864967565573613093 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1939688199333647744236447512106935203643982894049855 : Int) * 13555819090853541930466033694928330864967565573613093 = (1939688199333647744236447512106935203643982894049855 : Int) * 13555819090853541930466033694928330864967565573613093 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH4)) = q11EdgeS005G006082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 3 2 q11EdgeS005G006082P02LogH4 q11EdgeS005G006082P02LogH3 q11EdgeS005G006082P02LogH4_exact hBridge32
theorem q11EdgeS005G006082P02LogH2_exact : hsum (q11EdgeS005G006082P02LogY ^ 2) 2 4 = q11EdgeS005G006082P02LogH2 := by
  have hBridge1 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge8 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P02LogH2 = N3.frac (8577696842539950444710227770510792234005882561538925538044629537998312726176) (42824666890014586102754230755306088486267168645473059087418882890592136869255) := by simp only [q11EdgeS005G006082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P02LogH3 = N3.frac (1939688199333647744236447512106935203643982894049855) (13555819090853541930466033694928330864967565573613093) := by simp only [q11EdgeS005G006082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13555819090853541930466033694928330864967565573613093 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8564933378002917220550846151061217697253433729094611817483776578118427373851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9212228211722431921081 : Int) * (1939688199333647744236447512106935203643982894049855 : Int) * (8564933378002917220550846151061217697253433729094611817483776578118427373851 : Int) = (2552692907406644831876323889914907350489766488862744112170591975977070465 : Int) * 4422789448884964744657849 * 13555819090853541930466033694928330864967565573613093 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH3) = N3.frac (2552692907406644831876323889914907350489766488862744112170591975977070465) (8564933378002917220550846151061217697253433729094611817483776578118427373851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8564933378002917220550846151061217697253433729094611817483776578118427373851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42824666890014586102754230755306088486267168645473059087418882890592136869255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8564933378002917220550846151061217697253433729094611817483776578118427373851 + (2552692907406644831876323889914907350489766488862744112170591975977070465 : Int) * 5) * (42824666890014586102754230755306088486267168645473059087418882890592136869255 : Int) = (8577696842539950444710227770510792234005882561538925538044629537998312726176 : Int) * 5 * 8564933378002917220550846151061217697253433729094611817483776578118427373851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH3)) = N3.frac (8577696842539950444710227770510792234005882561538925538044629537998312726176) (42824666890014586102754230755306088486267168645473059087418882890592136869255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42824666890014586102754230755306088486267168645473059087418882890592136869255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42824666890014586102754230755306088486267168645473059087418882890592136869255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8577696842539950444710227770510792234005882561538925538044629537998312726176 : Int) * 42824666890014586102754230755306088486267168645473059087418882890592136869255 = (8577696842539950444710227770510792234005882561538925538044629537998312726176 : Int) * 42824666890014586102754230755306088486267168645473059087418882890592136869255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH3)) = q11EdgeS005G006082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 2 3 q11EdgeS005G006082P02LogH3 q11EdgeS005G006082P02LogH2 q11EdgeS005G006082P02LogH3_exact hBridge32
theorem q11EdgeS005G006082P02LogH1_exact : hsum (q11EdgeS005G006082P02LogY ^ 2) 1 5 = q11EdgeS005G006082P02LogH1 := by
  have hBridge1 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge8 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P02LogH1 = N3.frac (63213847991901051751965726172865630749425312419131893332406393174823526540486278185516697002335760421) (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495) := by simp only [q11EdgeS005G006082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P02LogH2 = N3.frac (8577696842539950444710227770510792234005882561538925538044629537998312726176) (42824666890014586102754230755306088486267168645473059087418882890592136869255) := by simp only [q11EdgeS005G006082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42824666890014586102754230755306088486267168645473059087418882890592136869255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9212228211722431921081 : Int) * (8577696842539950444710227770510792234005882561538925538044629537998312726176 : Int) * (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 : Int) = (79019700844448958389708120350997704220687892107617958851390533187202146235929943901243937994916256 : Int) * 4422789448884964744657849 * 42824666890014586102754230755306088486267168645473059087418882890592136869255 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH2) = N3.frac (79019700844448958389708120350997704220687892107617958851390533187202146235929943901243937994916256) (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 + (79019700844448958389708120350997704220687892107617958851390533187202146235929943901243937994916256 : Int) * 3) * (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 : Int) = (63213847991901051751965726172865630749425312419131893332406393174823526540486278185516697002335760421 : Int) * 3 * 189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH2)) = N3.frac (63213847991901051751965726172865630749425312419131893332406393174823526540486278185516697002335760421) (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63213847991901051751965726172865630749425312419131893332406393174823526540486278185516697002335760421 : Int) * 189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 = (63213847991901051751965726172865630749425312419131893332406393174823526540486278185516697002335760421 : Int) * 189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH2)) = q11EdgeS005G006082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 1 4 q11EdgeS005G006082P02LogH2 q11EdgeS005G006082P02LogH1 q11EdgeS005G006082P02LogH2_exact hBridge32
theorem q11EdgeS005G006082P02LogH0_exact : hsum (q11EdgeS005G006082P02LogY ^ 2) 0 6 = q11EdgeS005G006082P02LogH0 := by
  have hBridge1 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge8 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P02LogH0 = N3.frac (838278497662389862681415888425368839774951200598193518903077218764670096663541360586916936969683591904274270018616164254638356) (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255) := by simp only [q11EdgeS005G006082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P02LogH1 = N3.frac (63213847991901051751965726172865630749425312419131893332406393174823526540486278185516697002335760421) (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495) := by simp only [q11EdgeS005G006082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9212228211722431921081 : Int) * (63213847991901051751965726172865630749425312419131893332406393174823526540486278185516697002335760421 : Int) * (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 : Int) = (582340393842524270113741028301210826579297454622201598074319036880314271676668892520809499609939235370472654176127995335101 : Int) * 4422789448884964744657849 * 189404484873169808380728054157543899135613873581072826120665007924908973182751044724846359193022532495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH1) = N3.frac (582340393842524270113741028301210826579297454622201598074319036880314271676668892520809499609939235370472654176127995335101) (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 + (582340393842524270113741028301210826579297454622201598074319036880314271676668892520809499609939235370472654176127995335101 : Int) * 1) * (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 : Int) = (838278497662389862681415888425368839774951200598193518903077218764670096663541360586916936969683591904274270018616164254638356 : Int) * 1 * 837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH1)) = N3.frac (838278497662389862681415888425368839774951200598193518903077218764670096663541360586916936969683591904274270018616164254638356) (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (838278497662389862681415888425368839774951200598193518903077218764670096663541360586916936969683591904274270018616164254638356 : Int) * 837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 = (838278497662389862681415888425368839774951200598193518903077218764670096663541360586916936969683591904274270018616164254638356 : Int) * 837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P02LogY ^ 2) * q11EdgeS005G006082P02LogH1)) = q11EdgeS005G006082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 0 5 q11EdgeS005G006082P02LogH1 q11EdgeS005G006082P02LogH0 q11EdgeS005G006082P02LogH1_exact hBridge32
theorem q11EdgeS005G006082P02LogP0_exact : (q11EdgeS005G006082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P02LogP0 := by
  have hBridge1 : q11EdgeS005G006082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082P02LogP1_exact : (q11EdgeS005G006082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P02LogP1 := by
  have hBridge1 : q11EdgeS005G006082P02LogP1 = N3.frac (9212228211722431921081) (4422789448884964744657849) := by simp only [q11EdgeS005G006082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge10 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9212228211722431921081 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 1 * 4422789448884964744657849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P02LogP0 * (q11EdgeS005G006082P02LogY ^ 2)) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9212228211722431921081 : Int) * 4422789448884964744657849 = (9212228211722431921081 : Int) * 4422789448884964744657849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P02LogP0 * (q11EdgeS005G006082P02LogY ^ 2)) = q11EdgeS005G006082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 0 q11EdgeS005G006082P02LogP0 q11EdgeS005G006082P02LogP1 q11EdgeS005G006082P02LogP0_exact hBridge19
theorem q11EdgeS005G006082P02LogP2_exact : (q11EdgeS005G006082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P02LogP2 := by
  have hBridge1 : q11EdgeS005G006082P02LogP2 = N3.frac (84865148624854675969340535512778784212208561) (19561066509168170173832660454442035880184077306801) := by simp only [q11EdgeS005G006082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P02LogP1 = N3.frac (9212228211722431921081) (4422789448884964744657849) := by simp only [q11EdgeS005G006082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge10 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge9.trans hBridge8
  have hInt11 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19561066509168170173832660454442035880184077306801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9212228211722431921081 : Int) * (9212228211722431921081 : Int) * (19561066509168170173832660454442035880184077306801 : Int) = (84865148624854675969340535512778784212208561 : Int) * 4422789448884964744657849 * 4422789448884964744657849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P02LogP1 * (q11EdgeS005G006082P02LogY ^ 2)) = N3.frac (84865148624854675969340535512778784212208561) (19561066509168170173832660454442035880184077306801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19561066509168170173832660454442035880184077306801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19561066509168170173832660454442035880184077306801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (84865148624854675969340535512778784212208561 : Int) * 19561066509168170173832660454442035880184077306801 = (84865148624854675969340535512778784212208561 : Int) * 19561066509168170173832660454442035880184077306801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P02LogP1 * (q11EdgeS005G006082P02LogY ^ 2)) = q11EdgeS005G006082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 1 q11EdgeS005G006082P02LogP1 q11EdgeS005G006082P02LogP2 q11EdgeS005G006082P02LogP1_exact hBridge19
theorem q11EdgeS005G006082P02LogP3_exact : (q11EdgeS005G006082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P02LogP3 := by
  have hBridge1 : q11EdgeS005G006082P02LogP3 = N3.frac (781797116353903394093901001261644515849171196762919754897064574441) (86514478565686032530816627788497148457105391202975876944280571496145731049) := by simp only [q11EdgeS005G006082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P02LogP2 = N3.frac (84865148624854675969340535512778784212208561) (19561066509168170173832660454442035880184077306801) := by simp only [q11EdgeS005G006082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge10 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge9.trans hBridge8
  have hInt11 : (19561066509168170173832660454442035880184077306801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (86514478565686032530816627788497148457105391202975876944280571496145731049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84865148624854675969340535512778784212208561 : Int) * (9212228211722431921081 : Int) * (86514478565686032530816627788497148457105391202975876944280571496145731049 : Int) = (781797116353903394093901001261644515849171196762919754897064574441 : Int) * 19561066509168170173832660454442035880184077306801 * 4422789448884964744657849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P02LogP2 * (q11EdgeS005G006082P02LogY ^ 2)) = N3.frac (781797116353903394093901001261644515849171196762919754897064574441) (86514478565686032530816627788497148457105391202975876944280571496145731049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86514478565686032530816627788497148457105391202975876944280571496145731049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (86514478565686032530816627788497148457105391202975876944280571496145731049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (781797116353903394093901001261644515849171196762919754897064574441 : Int) * 86514478565686032530816627788497148457105391202975876944280571496145731049 = (781797116353903394093901001261644515849171196762919754897064574441 : Int) * 86514478565686032530816627788497148457105391202975876944280571496145731049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P02LogP2 * (q11EdgeS005G006082P02LogY ^ 2)) = q11EdgeS005G006082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 2 q11EdgeS005G006082P02LogP2 q11EdgeS005G006082P02LogP3 q11EdgeS005G006082P02LogP2_exact hBridge19
theorem q11EdgeS005G006082P02LogP4_exact : (q11EdgeS005G006082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P02LogP4 := by
  have hBridge1 : q11EdgeS005G006082P02LogP4 = N3.frac (7202093451118673499703622098132011330806050772094226144511031640791021772972121361690721) (382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601) := by simp only [q11EdgeS005G006082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P02LogP3 = N3.frac (781797116353903394093901001261644515849171196762919754897064574441) (86514478565686032530816627788497148457105391202975876944280571496145731049) := by simp only [q11EdgeS005G006082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge10 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge9.trans hBridge8
  have hInt11 : (86514478565686032530816627788497148457105391202975876944280571496145731049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (781797116353903394093901001261644515849171196762919754897064574441 : Int) * (9212228211722431921081 : Int) * (382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601 : Int) = (7202093451118673499703622098132011330806050772094226144511031640791021772972121361690721 : Int) * 86514478565686032530816627788497148457105391202975876944280571496145731049 * 4422789448884964744657849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P02LogP3 * (q11EdgeS005G006082P02LogY ^ 2)) = N3.frac (7202093451118673499703622098132011330806050772094226144511031640791021772972121361690721) (382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7202093451118673499703622098132011330806050772094226144511031640791021772972121361690721 : Int) * 382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601 = (7202093451118673499703622098132011330806050772094226144511031640791021772972121361690721 : Int) * 382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P02LogP3 * (q11EdgeS005G006082P02LogY ^ 2)) = q11EdgeS005G006082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 3 q11EdgeS005G006082P02LogP3 q11EdgeS005G006082P02LogP4 q11EdgeS005G006082P02LogP3_exact hBridge19
theorem q11EdgeS005G006082P02LogP5_exact : (q11EdgeS005G006082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P02LogP5 := by
  have hBridge1 : q11EdgeS005G006082P02LogP5 = N3.frac (66347328473856815730564360096198018380310707139441436294181143581135829644142847106588142931512236210201989401) (1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249) := by simp only [q11EdgeS005G006082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P02LogP4 = N3.frac (7202093451118673499703622098132011330806050772094226144511031640791021772972121361690721) (382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601) := by simp only [q11EdgeS005G006082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge10 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge9.trans hBridge8
  have hInt11 : (382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7202093451118673499703622098132011330806050772094226144511031640791021772972121361690721 : Int) * (9212228211722431921081 : Int) * (1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249 : Int) = (66347328473856815730564360096198018380310707139441436294181143581135829644142847106588142931512236210201989401 : Int) * 382635322976100622991369806378876563910331057739541062870030319040220147843941504494639109480853601 * 4422789448884964744657849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P02LogP4 * (q11EdgeS005G006082P02LogY ^ 2)) = N3.frac (66347328473856815730564360096198018380310707139441436294181143581135829644142847106588142931512236210201989401) (1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66347328473856815730564360096198018380310707139441436294181143581135829644142847106588142931512236210201989401 : Int) * 1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249 = (66347328473856815730564360096198018380310707139441436294181143581135829644142847106588142931512236210201989401 : Int) * 1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P02LogP4 * (q11EdgeS005G006082P02LogY ^ 2)) = q11EdgeS005G006082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 4 q11EdgeS005G006082P02LogP4 q11EdgeS005G006082P02LogP5 q11EdgeS005G006082P02LogP4_exact hBridge19
theorem q11EdgeS005G006082P02LogP6_exact : (q11EdgeS005G006082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P02LogP6 := by
  have hBridge1 : q11EdgeS005G006082P02LogP6 = N3.frac (611206731139278761815694084302915089918002615637994722436035085009680218289788276430989879906574597776787088586009665745012430462481) (7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401) := by simp only [q11EdgeS005G006082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P02LogP5 = N3.frac (66347328473856815730564360096198018380310707139441436294181143581135829644142847106588142931512236210201989401) (1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249) := by simp only [q11EdgeS005G006082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge10 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge9.trans hBridge8
  have hInt11 : (1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (66347328473856815730564360096198018380310707139441436294181143581135829644142847106588142931512236210201989401 : Int) * (9212228211722431921081 : Int) * (7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401 : Int) = (611206731139278761815694084302915089918002615637994722436035085009680218289788276430989879906574597776787088586009665745012430462481 : Int) * 1692315469229388562447075045246601270602771521502164277383844241874322792710837760998780055495098288220007671443313204564249 * 4422789448884964744657849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P02LogP5 * (q11EdgeS005G006082P02LogY ^ 2)) = N3.frac (611206731139278761815694084302915089918002615637994722436035085009680218289788276430989879906574597776787088586009665745012430462481) (7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (611206731139278761815694084302915089918002615637994722436035085009680218289788276430989879906574597776787088586009665745012430462481 : Int) * 7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401 = (611206731139278761815694084302915089918002615637994722436035085009680218289788276430989879906574597776787088586009665745012430462481 : Int) * 7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P02LogP5 * (q11EdgeS005G006082P02LogY ^ 2)) = q11EdgeS005G006082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02LogY ^ 2) 5 q11EdgeS005G006082P02LogP5 q11EdgeS005G006082P02LogP6 q11EdgeS005G006082P02LogP5_exact hBridge19
def q11EdgeS005G006082P02LogPositive : QI := ⟨((661692835729 : Rat) / 1099511627776), ((661692835731 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082P02LogPositive_exact : logPos q11EdgeS005G006082P02LogArgument q11EdgeS005G006082P02LogK = q11EdgeS005G006082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082P02LogArgument q11EdgeS005G006082P02LogK q11EdgeS005G006082P02LogDown q11EdgeS005G006082P02LogUp q11EdgeS005G006082P02LogY q11EdgeS005G006082P02LogH0 q11EdgeS005G006082P02LogP6 q11EdgeS005G006082P02LogPositive
    q11EdgeS005G006082P02LogDown_exact q11EdgeS005G006082P02LogUp_exact q11EdgeS005G006082P02LogY_exact q11EdgeS005G006082P02LogH0_exact q11EdgeS005G006082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P02LogDown = N3.frac (1003531274517) (1099511627776) := by simp only [q11EdgeS005G006082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P02LogUp = N3.frac (501765637259) (549755813888) := by simp only [q11EdgeS005G006082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P02LogY = N3.frac (-95980353259) (2103042902293) := by simp only [q11EdgeS005G006082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082P02LogH0 = N3.frac (838278497662389862681415888425368839774951200598193518903077218764670096663541360586916936969683591904274270018616164254638356) (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255) := by simp only [q11EdgeS005G006082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P02LogP6 = N3.frac (611206731139278761815694084302915089918002615637994722436035085009680218289788276430989879906574597776787088586009665745012430462481) (7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401) := by simp only [q11EdgeS005G006082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1003531274517 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2103042902293 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-95980353259 : Int) * 1 < (0 : Int) * 2103042902293 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G006082P02LogY) = N3.frac (95980353259) (2103042902293) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-95980353259) (2103042902293))
  have hInt18 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-95980353259 : Int) * (838278497662389862681415888425368839774951200598193518903077218764670096663541360586916936969683591904274270018616164254638356 : Int) * (1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 : Int) = (-80458266335059984738342797945362230498970786292900786061561645639188259466360377055089787184040468124428236948411131951487757838171002204 : Int) * 2103042902293 * 837696157268547338411302147397067628948371903143571317305002899727789782391864691694396127470073652668903797364440036259303255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0) = N3.frac (-80458266335059984738342797945362230498970786292900786061561645639188259466360377055089787184040468124428236948411131951487757838171002204) (1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-80458266335059984738342797945362230498970786292900786061561645639188259466360377055089787184040468124428236948411131951487757838171002204 : Int) * (1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 : Int) = (-160916532670119969476685595890724460997941572585801572123123291278376518932720754110179574368080936248856473896822263902975515676342004408 : Int) * 1 * 1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) = N3.frac (-160916532670119969476685595890724460997941572585801572123123291278376518932720754110179574368080936248856473896822263902975515676342004408) (1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15740760881290935593026193643825651639067912610739073873585274894065424626833234105453556098011083582446960225346288246644105377002033225694824084096827777339493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (95980353259 : Int) * (611206731139278761815694084302915089918002615637994722436035085009680218289788276430989879906574597776787088586009665745012430462481 : Int) * (15740760881290935593026193643825651639067912610739073873585274894065424626833234105453556098011083582446960225346288246644105377002033225694824084096827777339493 : Int) = (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579 : Int) * 2103042902293 * 7484755001492547952589926334140378474868023266604165099657227306466930566706253265682843350366425611221124542355388789749937522484884396146642640401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) = N3.frac (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579) (15740760881290935593026193643825651639067912610739073873585274894065424626833234105453556098011083582446960225346288246644105377002033225694824084096827777339493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2103042902293 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-95980353259 : Int) * (-95980353259 : Int) * (4422789448884964744657849 : Int) = (9212228211722431921081 : Int) * 2103042902293 * 2103042902293 := by decide +kernel
  have hBridge37 : (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) = N3.frac (9212228211722431921081) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G006082P02LogY ^ 2) = (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogY) := pow_two q11EdgeS005G006082P02LogY
  have hBridge39 : (q11EdgeS005G006082P02LogY ^ 2) = N3.frac (9212228211722431921081) (4422789448884964744657849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4422789448884964744657849 - (9212228211722431921081 : Int) * 1) * (4422789448884964744657849 : Int) = (4413577220673242312736768 : Int) * 1 * 4422789448884964744657849 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2)) = N3.frac (4413577220673242312736768) (4422789448884964744657849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15740760881290935593026193643825651639067912610739073873585274894065424626833234105453556098011083582446960225346288246644105377002033225694824084096827777339493 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4422789448884964744657849 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (15707974450207004334746006530622679978224967540211091042561271933256219604954080216439006019766878958660241199051160455225536380224385138625331960069503085182976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4413577220673242312736768 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579 : Int) * 4422789448884964744657849 * (15707974450207004334746006530622679978224967540211091042561271933256219604954080216439006019766878958660241199051160455225536380224385138625331960069503085182976 : Int) = (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579 : Int) * 15740760881290935593026193643825651639067912610739073873585274894065424626833234105453556098011083582446960225346288246644105377002033225694824084096827777339493 * (4413577220673242312736768 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))) = N3.frac (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579) (15707974450207004334746006530622679978224967540211091042561271933256219604954080216439006019766878958660241199051160455225536380224385138625331960069503085182976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (15707974450207004334746006530622679978224967540211091042561271933256219604954080216439006019766878958660241199051160455225536380224385138625331960069503085182976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (7853987225103502167373003265311339989112483770105545521280635966628109802477040108219503009883439479330120599525580227612768190112192569312665980034751542591488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579 : Int) * (7853987225103502167373003265311339989112483770105545521280635966628109802477040108219503009883439479330120599525580227612768190112192569312665980034751542591488 : Int) = (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579 : Int) * 1 * 15707974450207004334746006530622679978224967540211091042561271933256219604954080216439006019766878958660241199051160455225536380224385138625331960069503085182976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2)))) = N3.frac (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579) (7853987225103502167373003265311339989112483770105545521280635966628109802477040108219503009883439479330120599525580227612768190112192569312665980034751542591488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G006082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G006082P02LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G006082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((501765637259 : Int) * 1099511627776 - (1003531274517 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G006082P02LogUp - q11EdgeS005G006082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1003531274517 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1003531274517 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1003531274517 : Int) = (1 : Int) * 1099511627776 * (1003531274517 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P02LogUp - q11EdgeS005G006082P02LogDown) / q11EdgeS005G006082P02LogDown) = N3.frac (1) (1003531274517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7853987225103502167373003265311339989112483770105545521280635966628109802477040108219503009883439479330120599525580227612768190112192569312665980034751542591488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-160916532670119969476685595890724460997941572585801572123123291278376518932720754110179574368080936248856473896822263902975515676342004408 : Int) * 7853987225103502167373003265311339989112483770105545521280635966628109802477040108219503009883439479330120599525580227612768190112192569312665980034751542591488 - (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579 : Int) * 1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715) * (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 : Int) = (-118369590503760524773167951661987376559039199549951588047573377945415536514347577147500716967688667902122933635668670428500827960027411221624172241321898586582759 : Int) * 1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 * 7853987225103502167373003265311339989112483770105545521280635966628109802477040108219503009883439479330120599525580227612768190112192569312665980034751542591488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))))) = N3.frac (-118369590503760524773167951661987376559039199549951588047573377945415536514347577147500716967688667902122933635668670428500827960027411221624172241321898586582759) (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G006082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-118369590503760524773167951661987376559039199549951588047573377945415536514347577147500716967688667902122933635668670428500827960027411221624172241321898586582759 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520) * (123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 : Int) = (74375659103384251329003349188884350075060600588740090765284514283467298139380350119897921941184996038954007499296877777983216436666232392525159835148667977438212381547599064009 : Int) * 1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))))) + ((q11EdgeS005G006082P02LogK : Rat) * L2.lo)) = N3.frac (74375659103384251329003349188884350075060600588740090765284514283467298139380350119897921941184996038954007499296877777983216436666232392525159835148667977438212381547599064009) (123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7853987225103502167373003265311339989112483770105545521280635966628109802477040108219503009883439479330120599525580227612768190112192569312665980034751542591488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-160916532670119969476685595890724460997941572585801572123123291278376518932720754110179574368080936248856473896822263902975515676342004408 : Int) * 7853987225103502167373003265311339989112483770105545521280635966628109802477040108219503009883439479330120599525580227612768190112192569312665980034751542591488 + (58663837969026611089546438461670317093811640392620731121788300490547202786078111604163152408487015811251860792515334523394804493135099125575579 : Int) * 1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715) * (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 : Int) = (-118369590503760505414101421883205717008714507198746947089732048380574266324208415266923797561911838528282638834953452715386766429967018501338689506739187146641689 : Int) * 1761710957821739161976565307815272381861184070644192113410142513332311883627578028653134483718683678011283067400120738087531272517221863715 * 7853987225103502167373003265311339989112483770105545521280635966628109802477040108219503009883439479330120599525580227612768190112192569312665980034751542591488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))))) = N3.frac (-118369590503760505414101421883205717008714507198746947089732048380574266324208415266923797561911838528282638834953452715386766429967018501338689506739187146641689) (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1003531274517 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-118369590503760505414101421883205717008714507198746947089732048380574266324208415266923797561911838528282638834953452715386766429967018501338689506739187146641689 : Int) * 1003531274517 + (1 : Int) * 1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520) * (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 : Int) = (-118369590502469157625497824213056290710606813444818275653742210082216901395446981919467352893879264484897193994637300379432491047944647787595545997161443092943129 : Int) * 1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 * 1003531274517 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))))) + ((q11EdgeS005G006082P02LogUp - q11EdgeS005G006082P02LogDown) / q11EdgeS005G006082P02LogDown)) = N3.frac (-118369590502469157625497824213056290710606813444818275653742210082216901395446981919467352893879264484897193994637300379432491047944647787595545997161443092943129) (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G006082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-118369590502469157625497824213056290710606813444818275653742210082216901395446981919467352893879264484897193994637300379432491047944647787595545997161443092943129 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520) * (123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 : Int) = (74375659103507405697305316365424072871123921859101960910322616212680445315160827659201415649911699209261353618000923794977483596224002565749106692174669647090790724624851833911 : Int) * 1295907892142077857616545538776371098203559822067415011011304934493638117408711617856217996630767514089469898921720737556106751368511773936589886705734004527595520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))))) + ((q11EdgeS005G006082P02LogUp - q11EdgeS005G006082P02LogDown) / q11EdgeS005G006082P02LogDown)) + ((q11EdgeS005G006082P02LogK : Rat) * L2.hi)) = N3.frac (74375659103507405697305316365424072871123921859101960910322616212680445315160827659201415649911699209261353618000923794977483596224002565749106692174669647090790724624851833911) (123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (661692835729 : Int) * 123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 ≤ (74375659103384251329003349188884350075060600588740090765284514283467298139380350119897921941184996038954007499296877777983216436666232392525159835148667977438212381547599064009 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (74375659103384251329003349188884350075060600588740090765284514283467298139380350119897921941184996038954007499296877777983216436666232392525159835148667977438212381547599064009 : Int) * 1099511627776 < ((661692835729 : Int)+1) * 123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))))) + ((q11EdgeS005G006082P02LogK : Rat) * L2.lo))) = N3.frac (661692835729) 1099511627776 := root129_rdn_cert (661692835729 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((661692835731 : Int)-1) * 123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 < (74375659103507405697305316365424072871123921859101960910322616212680445315160827659201415649911699209261353618000923794977483596224002565749106692174669647090790724624851833911 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (74375659103507405697305316365424072871123921859101960910322616212680445315160827659201415649911699209261353618000923794977483596224002565749106692174669647090790724624851833911 : Int) * 1099511627776 ≤ (661692835731 : Int) * 123587407316406045686392358663212880916934950072041989422922604989398776760932122979757117903782607468554487125560830836878466736651589769038189573834801152000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))))) + ((q11EdgeS005G006082P02LogUp - q11EdgeS005G006082P02LogDown) / q11EdgeS005G006082P02LogDown)) + ((q11EdgeS005G006082P02LogK : Rat) * L2.hi))) = N3.frac (661692835731) 1099511627776 := root129_rup_cert (661692835731 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G006082P02LogPositive.lo = N3.frac (661692835729) (1099511627776) := by simp only [q11EdgeS005G006082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G006082P02LogPositive.hi = N3.frac (661692835731) (1099511627776) := by simp only [q11EdgeS005G006082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (661692835729 : Int) * 1099511627776 = (661692835729 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))))) + ((q11EdgeS005G006082P02LogK : Rat) * L2.lo))) = q11EdgeS005G006082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (661692835731 : Int) * 1099511627776 = (661692835731 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G006082P02LogY * q11EdgeS005G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P02LogY) * q11EdgeS005G006082P02LogP6) / ((1 : Rat) - (q11EdgeS005G006082P02LogY ^ 2))))) + ((q11EdgeS005G006082P02LogUp - q11EdgeS005G006082P02LogDown) / q11EdgeS005G006082P02LogDown)) + ((q11EdgeS005G006082P02LogK : Rat) * L2.hi))) = q11EdgeS005G006082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G006082P02LogValue : QI := ⟨((661692835729 : Rat) / 1099511627776), ((661692835731 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082P02LogValue_exact : logI q11EdgeS005G006082P02LogArgument = q11EdgeS005G006082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082P02LogArgument q11EdgeS005G006082P02LogK q11EdgeS005G006082P02LogPositive q11EdgeS005G006082P02LogValue q11EdgeS005G006082P02LogK_exact q11EdgeS005G006082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P02LogArgument = N3.frac (158381606859173673189461573918032836979730441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (158381606859173673189461573918032836979730441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P02LogPositive.lo = N3.frac (661692835729) (1099511627776) := by simp only [q11EdgeS005G006082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082P02LogPositive.hi = N3.frac (661692835731) (1099511627776) := by simp only [q11EdgeS005G006082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082P02LogValue.lo = N3.frac (661692835729) (1099511627776) := by simp only [q11EdgeS005G006082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082P02LogValue.hi = N3.frac (661692835731) (1099511627776) := by simp only [q11EdgeS005G006082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (661692835729 : Int) * 1099511627776 = (661692835729 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P02LogPositive.lo = q11EdgeS005G006082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (661692835731 : Int) * 1099511627776 = (661692835731 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082P02LogPositive.hi = q11EdgeS005G006082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082P02AtanMagnitude : Rat := ((6726540781751256065021 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P02AtanReduced : Rat := ((6726540781751256065021 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P02AtanRatio : Rat := ((-5003354320544975739916 : Rat) / 62725645608653768195063)
def q11EdgeS005G006082P02AtanDown : Rat := ((-43851651107 : Rat) / 549755813888)
def q11EdgeS005G006082P02AtanUp : Rat := ((-87703302213 : Rat) / 1099511627776)
def q11EdgeS005G006082P02AtanIndex : Nat := 3
theorem q11EdgeS005G006082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082P02AtanArgument = q11EdgeS005G006082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082P02AtanArgument = N3.frac (6726540781751256065021) (10636505815850000000000) := by simp only [q11EdgeS005G006082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (6726540781751256065021 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P02AtanMagnitude = N3.frac (6726540781751256065021) (10636505815850000000000) := by simp only [q11EdgeS005G006082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6726540781751256065021 : Int) * 10636505815850000000000 = (6726540781751256065021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P02AtanArgument = q11EdgeS005G006082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082P02AtanMagnitude = q11EdgeS005G006082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G006082P02AtanMagnitude = N3.frac (6726540781751256065021) (10636505815850000000000) := by simp only [q11EdgeS005G006082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (6726540781751256065021 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P02AtanReduced = N3.frac (6726540781751256065021) (10636505815850000000000) := by simp only [q11EdgeS005G006082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6726540781751256065021 : Int) * 10636505815850000000000 = (6726540781751256065021 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P02AtanMagnitude = q11EdgeS005G006082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P02AtanIndex_exact : atIdx q11EdgeS005G006082P02AtanReduced = q11EdgeS005G006082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G006082P02AtanReduced = N3.frac (6726540781751256065021) (10636505815850000000000) := by simp only [q11EdgeS005G006082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 10636505815850000000000 ≤ (6726540781751256065021 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 10636505815850000000000 ≤ (6726540781751256065021 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 10636505815850000000000 ≤ (6726540781751256065021 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G006082P02AtanIndex]
theorem q11EdgeS005G006082P02AtanRatio_exact : (q11EdgeS005G006082P02AtanReduced - (q11EdgeS005G006082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082P02AtanReduced * ((q11EdgeS005G006082P02AtanIndex : Rat) / 4)) = q11EdgeS005G006082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G006082P02AtanReduced = N3.frac (6726540781751256065021) (10636505815850000000000) := by simp only [q11EdgeS005G006082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G006082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G006082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G006082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((6726540781751256065021 : Int) * 4 - (3 : Int) * 10636505815850000000000) * (10636505815850000000000 : Int) = (-1250838580136243934979 : Int) * 10636505815850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082P02AtanReduced - ((q11EdgeS005G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1250838580136243934979) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6726540781751256065021 : Int) * (3 : Int) * (42546023263400000000000 : Int) = (20179622345253768195063 : Int) * 10636505815850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P02AtanReduced * ((q11EdgeS005G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (20179622345253768195063) (42546023263400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 42546023263400000000000 + (20179622345253768195063 : Int) * 1) * (42546023263400000000000 : Int) = (62725645608653768195063 : Int) * 1 * 42546023263400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082P02AtanReduced * ((q11EdgeS005G006082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (62725645608653768195063) (42546023263400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62725645608653768195063 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62725645608653768195063 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1250838580136243934979 : Int) * 42546023263400000000000 * (62725645608653768195063 : Int) = (-5003354320544975739916 : Int) * 10636505815850000000000 * (62725645608653768195063 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082P02AtanReduced - ((q11EdgeS005G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P02AtanReduced * ((q11EdgeS005G006082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5003354320544975739916) (62725645608653768195063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082P02AtanRatio = N3.frac (-5003354320544975739916) (62725645608653768195063) := by simp only [q11EdgeS005G006082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (62725645608653768195063 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (62725645608653768195063 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5003354320544975739916 : Int) * 62725645608653768195063 = (-5003354320544975739916 : Int) * 62725645608653768195063 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082P02AtanReduced - ((q11EdgeS005G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P02AtanReduced * ((q11EdgeS005G006082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082P02AtanDown_exact : rdn q11EdgeS005G006082P02AtanRatio = q11EdgeS005G006082P02AtanDown := by
  have hBridge1 : q11EdgeS005G006082P02AtanRatio = N3.frac (-5003354320544975739916) (62725645608653768195063) := by simp only [q11EdgeS005G006082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (62725645608653768195063 : Nat) := by decide +kernel
  have hInt3 : (-87703302214 : Int) * 62725645608653768195063 ≤ (-5003354320544975739916 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5003354320544975739916 : Int) * 1099511627776 < ((-87703302214 : Int)+1) * 62725645608653768195063 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082P02AtanRatio) = N3.frac (-87703302214) 1099511627776 := root129_rdn_cert (-87703302214 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-87703302214 : Int) * 549755813888 = (-43851651107 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082P02AtanRatio) = q11EdgeS005G006082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082P02AtanUp_exact : rup q11EdgeS005G006082P02AtanRatio = q11EdgeS005G006082P02AtanUp := by
  have hBridge1 : q11EdgeS005G006082P02AtanRatio = N3.frac (-5003354320544975739916) (62725645608653768195063) := by simp only [q11EdgeS005G006082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (62725645608653768195063 : Nat) := by decide +kernel
  have hInt3 : ((-87703302213 : Int)-1) * 62725645608653768195063 < (-5003354320544975739916 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5003354320544975739916 : Int) * 1099511627776 ≤ (-87703302213 : Int) * 62725645608653768195063 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082P02AtanRatio) = N3.frac (-87703302213) 1099511627776 := root129_rup_cert (-87703302213 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P02AtanUp = N3.frac (-87703302213) (1099511627776) := by simp only [q11EdgeS005G006082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-87703302213 : Int) * 1099511627776 = (-87703302213 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082P02AtanRatio) = q11EdgeS005G006082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082P02AtanH0 : Rat := ((792666157790053387871806017093758215529823192357064998999042876928274011892771183946018293615894516801226457354286704007 : Rat) / (315 * 2 ^ 390))
def q11EdgeS005G006082P02AtanH1 : Rat := ((872759055789089380961567492271957652920293312757939831495626701148851363111858752543081813762097 : Rat) / (315 * 2 ^ 312))
def q11EdgeS005G006082P02AtanH2 : Rat := ((1731374685632141911704812975181310203132301918137903597327505570936542167 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G006082P02AtanH3 : Rat := ((818047580882513832087562842997219991624464373165 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G006082P02AtanH4 : Rat := ((300658118017903612864813 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G006082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P02AtanP1 : Rat := ((1922967304810054325449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G006082P02AtanP2 : Rat := ((3697803255368444381260592249170634409051601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G006082P02AtanP3 : Rat := ((7110754759693702540177230700053474316231746357777387387888493849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G006082P02AtanP4 : Rat := ((13673748915413464689759509306504386597358075918290955864860163424833687093280280663201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G006082P02AtanP5 : Rat := ((26294172098522033693800289517686769328609041444505696240536848292078572003960331836637654273426684412102249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G006082P02AtanP6 : Rat := ((50562833252506645359272487021940630470875879979923843997079625008241508055493632009619741225537104462293411779068786445710834801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G006082P02AtanH6_exact : hsum (-q11EdgeS005G006082P02AtanDown ^ 2) 6 0 = q11EdgeS005G006082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge8 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (-1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082P02AtanH5_exact : hsum (-q11EdgeS005G006082P02AtanDown ^ 2) 5 1 = q11EdgeS005G006082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge8 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (-1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1922967304810054325449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH6)) = q11EdgeS005G006082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P02AtanDown ^ 2) 5 0 q11EdgeS005G006082P02AtanH6 q11EdgeS005G006082P02AtanH5 q11EdgeS005G006082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_55ac627230fd1ba0 : q11EdgeS005G006082P02AtanH4 = N3.frac (300658118017903612864813) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanH4_exact : hsum (-q11EdgeS005G006082P02AtanDown ^ 2) 4 2 = q11EdgeS005G006082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge8 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (-1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P02AtanH4 = N3.frac (300658118017903612864813) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_55ac627230fd1ba0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1922967304810054325449 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-174815209528186756859 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH5) = N3.frac (-174815209528186756859) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-174815209528186756859 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300658118017903612864813 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH5)) = N3.frac (300658118017903612864813) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300658118017903612864813 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300658118017903612864813 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH5)) = q11EdgeS005G006082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P02AtanDown ^ 2) 4 1 q11EdgeS005G006082P02AtanH5 q11EdgeS005G006082P02AtanH4 q11EdgeS005G006082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b64d385e4009c282 : q11EdgeS005G006082P02AtanH3 = N3.frac (818047580882513832087562842997219991624464373165) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanH3_exact : hsum (-q11EdgeS005G006082P02AtanDown ^ 2) 3 3 = q11EdgeS005G006082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge8 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (-1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P02AtanH3 = N3.frac (818047580882513832087562842997219991624464373165) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b64d385e4009c282
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P02AtanH4 = N3.frac (300658118017903612864813) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_55ac627230fd1ba0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1922967304810054325449 : Int) * (300658118017903612864813 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-578155730874151343144267915098458133142526037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH4) = N3.frac (-578155730874151343144267915098458133142526037) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-578155730874151343144267915098458133142526037 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (818047580882513832087562842997219991624464373165 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH4)) = N3.frac (818047580882513832087562842997219991624464373165) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (818047580882513832087562842997219991624464373165 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (818047580882513832087562842997219991624464373165 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH4)) = q11EdgeS005G006082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P02AtanDown ^ 2) 3 2 q11EdgeS005G006082P02AtanH4 q11EdgeS005G006082P02AtanH3 q11EdgeS005G006082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5189b108539fcb71 : q11EdgeS005G006082P02AtanH2 = N3.frac (1731374685632141911704812975181310203132301918137903597327505570936542167) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanH2_exact : hsum (-q11EdgeS005G006082P02AtanDown ^ 2) 2 4 = q11EdgeS005G006082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge8 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (-1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P02AtanH2 = N3.frac (1731374685632141911704812975181310203132301918137903597327505570936542167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5189b108539fcb71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P02AtanH3 = N3.frac (818047580882513832087562842997219991624464373165) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b64d385e4009c282
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1922967304810054325449 : Int) * (818047580882513832087562842997219991624464373165 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-1573078751816032545749100422500042177075508569806762914690106692176085 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH3) = N3.frac (-1573078751816032545749100422500042177075508569806762914690106692176085) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-1573078751816032545749100422500042177075508569806762914690106692176085 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1731374685632141911704812975181310203132301918137903597327505570936542167 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH3)) = N3.frac (1731374685632141911704812975181310203132301918137903597327505570936542167) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1731374685632141911704812975181310203132301918137903597327505570936542167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1731374685632141911704812975181310203132301918137903597327505570936542167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH3)) = q11EdgeS005G006082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P02AtanDown ^ 2) 2 3 q11EdgeS005G006082P02AtanH3 q11EdgeS005G006082P02AtanH2 q11EdgeS005G006082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_251fadbbc1154a87 : q11EdgeS005G006082P02AtanH1 = N3.frac (872759055789089380961567492271957652920293312757939831495626701148851363111858752543081813762097) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanH1_exact : hsum (-q11EdgeS005G006082P02AtanDown ^ 2) 1 5 = q11EdgeS005G006082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge8 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (-1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P02AtanH1 = N3.frac (872759055789089380961567492271957652920293312757939831495626701148851363111858752543081813762097) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_251fadbbc1154a87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P02AtanH2 = N3.frac (1731374685632141911704812975181310203132301918137903597327505570936542167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5189b108539fcb71
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1922967304810054325449 : Int) * (1731374685632141911704812975181310203132301918137903597327505570936542167 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-3329376912846395020765629399147706584722213989906031177964583309480946290357098052273729707983 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH2) = N3.frac (-3329376912846395020765629399147706584722213989906031177964583309480946290357098052273729707983) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-3329376912846395020765629399147706584722213989906031177964583309480946290357098052273729707983 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (872759055789089380961567492271957652920293312757939831495626701148851363111858752543081813762097 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH2)) = N3.frac (872759055789089380961567492271957652920293312757939831495626701148851363111858752543081813762097) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (872759055789089380961567492271957652920293312757939831495626701148851363111858752543081813762097 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (872759055789089380961567492271957652920293312757939831495626701148851363111858752543081813762097 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH2)) = q11EdgeS005G006082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P02AtanDown ^ 2) 1 4 q11EdgeS005G006082P02AtanH2 q11EdgeS005G006082P02AtanH1 q11EdgeS005G006082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b74dba3a094a73b5 : q11EdgeS005G006082P02AtanH0 = N3.frac (792666157790053387871806017093758215529823192357064998999042876928274011892771183946018293615894516801226457354286704007) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanH0_exact : hsum (-q11EdgeS005G006082P02AtanDown ^ 2) 0 6 = q11EdgeS005G006082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge8 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (-1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P02AtanH0 = N3.frac (792666157790053387871806017093758215529823192357064998999042876928274011892771183946018293615894516801226457354286704007) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b74dba3a094a73b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P02AtanH1 = N3.frac (872759055789089380961567492271957652920293312757939831495626701148851363111858752543081813762097) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_251fadbbc1154a87
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1922967304810054325449 : Int) * (872759055789089380961567492271957652920293312757939831495626701148851363111858752543081813762097 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-1678287129259313047739431325137038780584351335518405826794718101319739020612581980093314082585382517435162930298706553 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH1) = N3.frac (-1678287129259313047739431325137038780584351335518405826794718101319739020612581980093314082585382517435162930298706553) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-1678287129259313047739431325137038780584351335518405826794718101319739020612581980093314082585382517435162930298706553 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (792666157790053387871806017093758215529823192357064998999042876928274011892771183946018293615894516801226457354286704007 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH1)) = N3.frac (792666157790053387871806017093758215529823192357064998999042876928274011892771183946018293615894516801226457354286704007) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (792666157790053387871806017093758215529823192357064998999042876928274011892771183946018293615894516801226457354286704007 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (792666157790053387871806017093758215529823192357064998999042876928274011892771183946018293615894516801226457354286704007 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P02AtanDown ^ 2)) * q11EdgeS005G006082P02AtanH1)) = q11EdgeS005G006082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P02AtanDown ^ 2) 0 5 q11EdgeS005G006082P02AtanH1 q11EdgeS005G006082P02AtanH0 q11EdgeS005G006082P02AtanH1_exact hBridge33
theorem q11EdgeS005G006082P02AtanP0_exact : (q11EdgeS005G006082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G006082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e6e4c8a83bdc2b00 : q11EdgeS005G006082P02AtanP1 = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanP1_exact : (q11EdgeS005G006082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G006082P02AtanP1 = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6e4c8a83bdc2b00
  have hBridge2 : q11EdgeS005G006082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge10 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1922967304810054325449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P02AtanP0 * (q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1922967304810054325449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1922967304810054325449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P02AtanP0 * (q11EdgeS005G006082P02AtanDown ^ 2)) = q11EdgeS005G006082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02AtanDown ^ 2) 0 q11EdgeS005G006082P02AtanP0 q11EdgeS005G006082P02AtanP1 q11EdgeS005G006082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0e523153c75c0ac2 : q11EdgeS005G006082P02AtanP2 = N3.frac (3697803255368444381260592249170634409051601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanP2_exact : (q11EdgeS005G006082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G006082P02AtanP2 = N3.frac (3697803255368444381260592249170634409051601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0e523153c75c0ac2
  have hBridge2 : q11EdgeS005G006082P02AtanP1 = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6e4c8a83bdc2b00
  have hBridge3 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge10 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1922967304810054325449 : Int) * (1922967304810054325449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3697803255368444381260592249170634409051601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P02AtanP1 * (q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (3697803255368444381260592249170634409051601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3697803255368444381260592249170634409051601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3697803255368444381260592249170634409051601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P02AtanP1 * (q11EdgeS005G006082P02AtanDown ^ 2)) = q11EdgeS005G006082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02AtanDown ^ 2) 1 q11EdgeS005G006082P02AtanP1 q11EdgeS005G006082P02AtanP2 q11EdgeS005G006082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b902548e46278b24 : q11EdgeS005G006082P02AtanP3 = N3.frac (7110754759693702540177230700053474316231746357777387387888493849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanP3_exact : (q11EdgeS005G006082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G006082P02AtanP3 = N3.frac (7110754759693702540177230700053474316231746357777387387888493849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b902548e46278b24
  have hBridge2 : q11EdgeS005G006082P02AtanP2 = N3.frac (3697803255368444381260592249170634409051601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0e523153c75c0ac2
  have hBridge3 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge10 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3697803255368444381260592249170634409051601 : Int) * (1922967304810054325449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7110754759693702540177230700053474316231746357777387387888493849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P02AtanP2 * (q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (7110754759693702540177230700053474316231746357777387387888493849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7110754759693702540177230700053474316231746357777387387888493849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7110754759693702540177230700053474316231746357777387387888493849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P02AtanP2 * (q11EdgeS005G006082P02AtanDown ^ 2)) = q11EdgeS005G006082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02AtanDown ^ 2) 2 q11EdgeS005G006082P02AtanP2 q11EdgeS005G006082P02AtanP3 q11EdgeS005G006082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e5478d450ff51c0 : q11EdgeS005G006082P02AtanP4 = N3.frac (13673748915413464689759509306504386597358075918290955864860163424833687093280280663201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanP4_exact : (q11EdgeS005G006082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G006082P02AtanP4 = N3.frac (13673748915413464689759509306504386597358075918290955864860163424833687093280280663201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e5478d450ff51c0
  have hBridge2 : q11EdgeS005G006082P02AtanP3 = N3.frac (7110754759693702540177230700053474316231746357777387387888493849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b902548e46278b24
  have hBridge3 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge10 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7110754759693702540177230700053474316231746357777387387888493849 : Int) * (1922967304810054325449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13673748915413464689759509306504386597358075918290955864860163424833687093280280663201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P02AtanP3 * (q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (13673748915413464689759509306504386597358075918290955864860163424833687093280280663201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13673748915413464689759509306504386597358075918290955864860163424833687093280280663201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13673748915413464689759509306504386597358075918290955864860163424833687093280280663201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P02AtanP3 * (q11EdgeS005G006082P02AtanDown ^ 2)) = q11EdgeS005G006082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02AtanDown ^ 2) 3 q11EdgeS005G006082P02AtanP3 q11EdgeS005G006082P02AtanP4 q11EdgeS005G006082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c3d1dc173c11f06 : q11EdgeS005G006082P02AtanP5 = N3.frac (26294172098522033693800289517686769328609041444505696240536848292078572003960331836637654273426684412102249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanP5_exact : (q11EdgeS005G006082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G006082P02AtanP5 = N3.frac (26294172098522033693800289517686769328609041444505696240536848292078572003960331836637654273426684412102249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c3d1dc173c11f06
  have hBridge2 : q11EdgeS005G006082P02AtanP4 = N3.frac (13673748915413464689759509306504386597358075918290955864860163424833687093280280663201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e5478d450ff51c0
  have hBridge3 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge10 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13673748915413464689759509306504386597358075918290955864860163424833687093280280663201 : Int) * (1922967304810054325449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (26294172098522033693800289517686769328609041444505696240536848292078572003960331836637654273426684412102249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P02AtanP4 * (q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (26294172098522033693800289517686769328609041444505696240536848292078572003960331836637654273426684412102249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26294172098522033693800289517686769328609041444505696240536848292078572003960331836637654273426684412102249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (26294172098522033693800289517686769328609041444505696240536848292078572003960331836637654273426684412102249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P02AtanP4 * (q11EdgeS005G006082P02AtanDown ^ 2)) = q11EdgeS005G006082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02AtanDown ^ 2) 4 q11EdgeS005G006082P02AtanP4 q11EdgeS005G006082P02AtanP5 q11EdgeS005G006082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c685dc32609d3545 : q11EdgeS005G006082P02AtanP6 = N3.frac (50562833252506645359272487021940630470875879979923843997079625008241508055493632009619741225537104462293411779068786445710834801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanP6_exact : (q11EdgeS005G006082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G006082P02AtanP6 = N3.frac (50562833252506645359272487021940630470875879979923843997079625008241508055493632009619741225537104462293411779068786445710834801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c685dc32609d3545
  have hBridge2 : q11EdgeS005G006082P02AtanP5 = N3.frac (26294172098522033693800289517686769328609041444505696240536848292078572003960331836637654273426684412102249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c3d1dc173c11f06
  have hBridge3 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43851651107 : Int) * (-43851651107 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1922967304810054325449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P02AtanDown ^ 2) = (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanDown) := pow_two q11EdgeS005G006082P02AtanDown
  have hBridge10 : (q11EdgeS005G006082P02AtanDown ^ 2) = N3.frac (1922967304810054325449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26294172098522033693800289517686769328609041444505696240536848292078572003960331836637654273426684412102249 : Int) * (1922967304810054325449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (50562833252506645359272487021940630470875879979923843997079625008241508055493632009619741225537104462293411779068786445710834801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P02AtanP5 * (q11EdgeS005G006082P02AtanDown ^ 2)) = N3.frac (50562833252506645359272487021940630470875879979923843997079625008241508055493632009619741225537104462293411779068786445710834801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50562833252506645359272487021940630470875879979923843997079625008241508055493632009619741225537104462293411779068786445710834801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (50562833252506645359272487021940630470875879979923843997079625008241508055493632009619741225537104462293411779068786445710834801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P02AtanP5 * (q11EdgeS005G006082P02AtanDown ^ 2)) = q11EdgeS005G006082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P02AtanDown ^ 2) 5 q11EdgeS005G006082P02AtanP5 q11EdgeS005G006082P02AtanP6 q11EdgeS005G006082P02AtanP5_exact hBridge19
def q11EdgeS005G006082P02AtanSeries : QI := ⟨((-136571248916812981686786804624521203345431495640696849690224745612124392302821841694828410918574877671898006112572907869724660345357061430656295608210261633 : Rat) / (4095 * 2 ^ 507)), ((-136571248915251091608304546690125175961821517368575527649619415896566026838755765171304782132535455424359080761712010118000732682580434002467559134239816063 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G006082P02AtanShifted : QI := ⟨((92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607 : Rat) / (390529632568359375 * 2 ^ 507)), ((92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G006082P02AtanPositive : QI := ⟨((92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607 : Rat) / (390529632568359375 * 2 ^ 507)), ((92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G006082P02AtanValue : QI := ⟨((310009474253 : Rat) / 549755813888), ((155004737127 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_60f0663a537c24da : q11EdgeS005G006082P02AtanSeries.lo = N3.frac (-136571248916812981686786804624521203345431495640696849690224745612124392302821841694828410918574877671898006112572907869724660345357061430656295608210261633) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7c9e8a2eaa35d94 : q11EdgeS005G006082P02AtanSeries.hi = N3.frac (-136571248915251091608304546690125175961821517368575527649619415896566026838755765171304782132535455424359080761712010118000732682580434002467559134239816063) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanSeries_exact : atser q11EdgeS005G006082P02AtanRatio = q11EdgeS005G006082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082P02AtanRatio q11EdgeS005G006082P02AtanDown q11EdgeS005G006082P02AtanUp q11EdgeS005G006082P02AtanH0 q11EdgeS005G006082P02AtanP6 q11EdgeS005G006082P02AtanSeries
    q11EdgeS005G006082P02AtanDown_exact q11EdgeS005G006082P02AtanUp_exact q11EdgeS005G006082P02AtanH0_exact q11EdgeS005G006082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P02AtanDown = N3.frac (-43851651107) (549755813888) := by simp only [q11EdgeS005G006082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P02AtanUp = N3.frac (-87703302213) (1099511627776) := by simp only [q11EdgeS005G006082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P02AtanH0 = N3.frac (792666157790053387871806017093758215529823192357064998999042876928274011892771183946018293615894516801226457354286704007) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b74dba3a094a73b5
  have hBridge7 : q11EdgeS005G006082P02AtanP6 = N3.frac (50562833252506645359272487021940630470875879979923843997079625008241508055493632009619741225537104462293411779068786445710834801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c685dc32609d3545
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-43851651107 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-43851651107 : Int) * (792666157790053387871806017093758215529823192357064998999042876928274011892771183946018293615894516801226457354286704007 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (-34759719795735631319857782703578763374828715784638963302627332465992211833216970653784113733483691820481732277597794834963942885749 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanH0) = N3.frac (-34759719795735631319857782703578763374828715784638963302627332465992211833216970653784113733483691820481732277597794834963942885749) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G006082P02AtanDown) = N3.frac (43851651107) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43851651107) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43851651107 : Int) * (50562833252506645359272487021940630470875879979923843997079625008241508055493632009619741225537104462293411779068786445710834801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2217263722770339445493797768230325981476462213581226571390232042759798610845036745546092159961877703563503530400408588571202124303165774707 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G006082P02AtanDown) * q11EdgeS005G006082P02AtanP6) = N3.frac (2217263722770339445493797768230325981476462213581226571390232042759798610845036745546092159961877703563503530400408588571202124303165774707) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2217263722770339445493797768230325981476462213581226571390232042759798610845036745546092159961877703563503530400408588571202124303165774707 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2217263722770339445493797768230325981476462213581226571390232042759798610845036745546092159961877703563503530400408588571202124303165774707 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G006082P02AtanDown) * q11EdgeS005G006082P02AtanP6) / (13 : Rat)) = N3.frac (2217263722770339445493797768230325981476462213581226571390232042759798610845036745546092159961877703563503530400408588571202124303165774707) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-34759719795735631319857782703578763374828715784638963302627332465992211833216970653784113733483691820481732277597794834963942885749 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2217263722770339445493797768230325981476462213581226571390232042759798610845036745546092159961877703563503530400408588571202124303165774707 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-136571248916812981686786804624521203345431495640696849690224745612124392302821841694828410918574877671898006112572907869724660345357061430656295608210261633 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanH0) - (((-q11EdgeS005G006082P02AtanDown) * q11EdgeS005G006082P02AtanP6) / (13 : Rat))) = N3.frac (-136571248916812981686786804624521203345431495640696849690224745612124392302821841694828410918574877671898006112572907869724660345357061430656295608210261633) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-34759719795735631319857782703578763374828715784638963302627332465992211833216970653784113733483691820481732277597794834963942885749 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2217263722770339445493797768230325981476462213581226571390232042759798610845036745546092159961877703563503530400408588571202124303165774707 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-136571248916811584810641459310670542252837510535328519519030189439384416456634903021703578545425183633837230129619662862500508087946261573317984613772196223 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanH0) + (((-q11EdgeS005G006082P02AtanDown) * q11EdgeS005G006082P02AtanP6) / (13 : Rat))) = N3.frac (-136571248916811584810641459310670542252837510535328519519030189439384416456634903021703578545425183633837230129619662862500508087946261573317984613772196223) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-87703302213 : Int) * 549755813888 - (-43851651107 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G006082P02AtanUp - q11EdgeS005G006082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-136571248916811584810641459310670542252837510535328519519030189439384416456634903021703578545425183633837230129619662862500508087946261573317984613772196223 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (-136571248915251091608304546690125175961821517368575527649619415896566026838755765171304782132535455424359080761712010118000732682580434002467559134239816063 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanH0) + (((-q11EdgeS005G006082P02AtanDown) * q11EdgeS005G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P02AtanUp - q11EdgeS005G006082P02AtanDown)) = N3.frac (-136571248915251091608304546690125175961821517368575527649619415896566026838755765171304782132535455424359080761712010118000732682580434002467559134239816063) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G006082P02AtanSeries.lo = N3.frac (-136571248916812981686786804624521203345431495640696849690224745612124392302821841694828410918574877671898006112572907869724660345357061430656295608210261633) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60f0663a537c24da
  have hBridge53 : q11EdgeS005G006082P02AtanSeries.hi = N3.frac (-136571248915251091608304546690125175961821517368575527649619415896566026838755765171304782132535455424359080761712010118000732682580434002467559134239816063) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7c9e8a2eaa35d94
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-136571248916812981686786804624521203345431495640696849690224745612124392302821841694828410918574877671898006112572907869724660345357061430656295608210261633 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-136571248916812981686786804624521203345431495640696849690224745612124392302821841694828410918574877671898006112572907869724660345357061430656295608210261633 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanH0) - (((-q11EdgeS005G006082P02AtanDown) * q11EdgeS005G006082P02AtanP6) / (13 : Rat))) = q11EdgeS005G006082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-136571248915251091608304546690125175961821517368575527649619415896566026838755765171304782132535455424359080761712010118000732682580434002467559134239816063 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (-136571248915251091608304546690125175961821517368575527649619415896566026838755765171304782132535455424359080761712010118000732682580434002467559134239816063 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G006082P02AtanDown * q11EdgeS005G006082P02AtanH0) + (((-q11EdgeS005G006082P02AtanDown) * q11EdgeS005G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P02AtanUp - q11EdgeS005G006082P02AtanDown)) = q11EdgeS005G006082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_89dfd85d3e74a524 : q11EdgeS005G006082P02AtanShifted.lo = N3.frac (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb4095e1d2429a0e : q11EdgeS005G006082P02AtanShifted.hi = N3.frac (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanShifted_exact : atanS q11EdgeS005G006082P02AtanReduced = q11EdgeS005G006082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082P02AtanReduced q11EdgeS005G006082P02AtanRatio q11EdgeS005G006082P02AtanIndex q11EdgeS005G006082P02AtanSeries q11EdgeS005G006082P02AtanShifted
    q11EdgeS005G006082P02AtanIndex_exact q11EdgeS005G006082P02AtanRatio_exact q11EdgeS005G006082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P02AtanSeries.lo = N3.frac (-136571248916812981686786804624521203345431495640696849690224745612124392302821841694828410918574877671898006112572907869724660345357061430656295608210261633) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60f0663a537c24da
  have hBridge9 : q11EdgeS005G006082P02AtanSeries.hi = N3.frac (-136571248915251091608304546690125175961821517368575527649619415896566026838755765171304782132535455424359080761712010118000732682580434002467559134239816063) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7c9e8a2eaa35d94
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-136571248916812981686786804624521203345431495640696849690224745612124392302821841694828410918574877671898006112572907869724660345357061430656295608210261633 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G006082P02AtanSeries.lo) = N3.frac (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (-136571248915251091608304546690125175961821517368575527649619415896566026838755765171304782132535455424359080761712010118000732682580434002467559134239816063 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G006082P02AtanSeries.hi) = N3.frac (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082P02AtanShifted.lo = N3.frac (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89dfd85d3e74a524
  have hBridge21 : q11EdgeS005G006082P02AtanShifted.hi = N3.frac (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb4095e1d2429a0e
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G006082P02AtanSeries.lo) = q11EdgeS005G006082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G006082P02AtanSeries.hi) = q11EdgeS005G006082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d7c8cdfbc8575d4e : q11EdgeS005G006082P02AtanPositive.lo = N3.frac (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1782d35595fbba82 : q11EdgeS005G006082P02AtanPositive.hi = N3.frac (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P02AtanPositive_exact : atanP q11EdgeS005G006082P02AtanMagnitude = q11EdgeS005G006082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082P02AtanMagnitude q11EdgeS005G006082P02AtanReduced q11EdgeS005G006082P02AtanShifted q11EdgeS005G006082P02AtanPositive
    q11EdgeS005G006082P02AtanReduced_exact q11EdgeS005G006082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P02AtanMagnitude = N3.frac (6726540781751256065021) (10636505815850000000000) := by simp only [q11EdgeS005G006082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (6726540781751256065021 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P02AtanShifted.lo = N3.frac (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89dfd85d3e74a524
  have hBridge10 : q11EdgeS005G006082P02AtanShifted.hi = N3.frac (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb4095e1d2429a0e
  have hBridge11 : q11EdgeS005G006082P02AtanPositive.lo = N3.frac (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7c8cdfbc8575d4e
  have hBridge12 : q11EdgeS005G006082P02AtanPositive.hi = N3.frac (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1782d35595fbba82
  have hInt13 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082P02AtanShifted.lo = q11EdgeS005G006082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082P02AtanShifted.hi = q11EdgeS005G006082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082P02AtanValue_exact : atanI q11EdgeS005G006082P02AtanArgument = q11EdgeS005G006082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082P02AtanArgument q11EdgeS005G006082P02AtanMagnitude q11EdgeS005G006082P02AtanPositive q11EdgeS005G006082P02AtanValue
    q11EdgeS005G006082P02AtanMagnitude_exact q11EdgeS005G006082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P02AtanArgument = N3.frac (6726540781751256065021) (10636505815850000000000) := by simp only [q11EdgeS005G006082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (6726540781751256065021 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P02AtanPositive.lo = N3.frac (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7c8cdfbc8575d4e
  have hBridge10 : q11EdgeS005G006082P02AtanPositive.hi = N3.frac (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1782d35595fbba82
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (620018948506 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 128212286682555595884334961281734786105098173375534636734513324305971659968325126547808179219484680931305560505544582548441797929528983971467903807627299069511046143148032 rfl
  have hInt13 : (92271361776820754298163191186081964052286500638595960943313778303643155283100574688263291330781034370963606009770525840605255892031927544979358090081825125139333339638607 : Int) * 1099511627776 < ((620018948506 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35417285330807452915762839115103818977020346870392491108920246889751825093651708196417785478691314229007927916115066997246003163676590791146602057588700930488953856851967 rfl
  have hBridge14 : (rdn q11EdgeS005G006082P02AtanPositive.lo) = N3.frac (620018948506) 1099511627776 := root129_rdn_cert (620018948506 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((620018948508 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 128358759942566373742665061274763494832093544572782290419368363764513298917714265349075306598874347703879145151896832024068415377803555963353365144283239202964589560987647 rfl
  have hInt17 : (92271361776969707743616647907905739258489588615395971282309826736032633804840690667174204633847564261236370235010703345596418805080569638161819618016999767475495208785073 : Int) * 1099511627776 ≤ (620018948508 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35270812070796675057432739122075110250024975673144837424065207431210186144262569395150658099301647456434343269762817521619385715402018799261140720932760797035410439012352 rfl
  have hBridge18 : (rup q11EdgeS005G006082P02AtanPositive.hi) = N3.frac (620018948508) 1099511627776 := root129_rup_cert (620018948508 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082P02AtanValue.lo = N3.frac (310009474253) (549755813888) := by simp only [q11EdgeS005G006082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082P02AtanValue.hi = N3.frac (155004737127) (274877906944) := by simp only [q11EdgeS005G006082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (620018948506 : Int) * 549755813888 = (310009474253 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082P02AtanPositive.lo) = q11EdgeS005G006082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (620018948508 : Int) * 274877906944 = (155004737127 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082P02AtanPositive.hi) = q11EdgeS005G006082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082P02 : EV := ⟨⟨((152916096255 : Rat) / 1099511627776), ((152916096259 : Rat) / 1099511627776)⟩, ⟨((661692835729 : Rat) / 2199023255552), ((661692835731 : Rat) / 2199023255552)⟩, ⟨((310009474253 : Rat) / 549755813888), ((155004737127 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G006082P02AtU_exact : edge q11EdgeS005G006082P02U q11EdgeS005G006082Y = q11EdgeS005G006082P02 := by
  refine q11Edge082_exact q11EdgeS005G006082P02U q11EdgeS005G006082Y q11EdgeS005G006082P02LogArgument q11EdgeS005G006082P02AtanArgument q11EdgeS005G006082P02LogValue q11EdgeS005G006082P02AtanValue q11EdgeS005G006082P02
    q11EdgeS005G006082P02LogArgument_exact q11EdgeS005G006082P02AtanArgument_exact q11EdgeS005G006082P02LogValue_exact q11EdgeS005G006082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P02U = N3.frac (6726540781751256065021) (9314763485464078645000) := by simp only [q11EdgeS005G006082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (6726540781751256065021 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082P02LogValue.lo = N3.frac (661692835729) (1099511627776) := by simp only [q11EdgeS005G006082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082P02LogValue.hi = N3.frac (661692835731) (1099511627776) := by simp only [q11EdgeS005G006082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (661692835729 : Int) * (2199023255552 : Int) = (661692835729 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.lo) = N3.frac (661692835729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (661692835731 : Int) * (2199023255552 : Int) = (661692835731 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.hi) = N3.frac (661692835731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082P02AtanValue.lo = N3.frac (310009474253) (549755813888) := by simp only [q11EdgeS005G006082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082P02AtanValue.hi = N3.frac (155004737127) (274877906944) := by simp only [q11EdgeS005G006082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((661692835729 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1537330419823 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1537330419823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6726540781751256065021 : Int) * (-1537330419823 : Int) * (20483381524502112851480060887040000 : Int) = (-10340915763966189103596308915311283 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.lo) - (1 : Rat))) = N3.frac (-10340915763966189103596308915311283) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (310009474253 : Int) * (8001320908008637832609398784 : Int) = (5152214962282242709859453125 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082P02AtanValue.lo) = N3.frac (5152214962282242709859453125) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-10340915763966189103596308915311283 : Int) * 8001320908008637832609398784 + (5152214962282242709859453125 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (2848754539476352233643891084688717 : Int) * 20483381524502112851480060887040000 * 8001320908008637832609398784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P02AtanValue.lo)) = N3.frac (2848754539476352233643891084688717) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((661692835731 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1537330419821 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1537330419821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (6726540781751256065021 : Int) * (-1537330419821 : Int) * (20483381524502112851480060887040000 : Int) = (-10340915763952736022032806403181241 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.hi) - (1 : Rat))) = N3.frac (-10340915763952736022032806403181241) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (155004737127 : Int) * (4000660454004318916304699392 : Int) = (2576107481149431125098359375 : Int) * 1862952697092815729 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082P02AtanValue.hi) = N3.frac (2576107481149431125098359375) (4000660454004318916304699392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (20483381524502112851480060887040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-10340915763952736022032806403181241 : Int) * 4000660454004318916304699392 + (2576107481149431125098359375 : Int) * 20483381524502112851480060887040000) * (20483381524502112851480060887040000 : Int) = (2848754539532351338470793596818759 : Int) * 20483381524502112851480060887040000 * 4000660454004318916304699392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P02AtanValue.hi)) = N3.frac (2848754539532351338470793596818759) (20483381524502112851480060887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt79 : (152916096255 : Int) * 20483381524502112851480060887040000 ≤ (2848754539476352233643891084688717 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2848754539476352233643891084688717 : Int) * 1099511627776 < ((152916096255 : Int)+1) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P02AtanValue.lo))) = N3.frac (152916096255) 1099511627776 := root129_rdn_cert (152916096255 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20483381524502112851480060887040000 : Nat) := by decide +kernel
  have hInt83 : ((152916096259 : Int)-1) * 20483381524502112851480060887040000 < (2848754539532351338470793596818759 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2848754539532351338470793596818759 : Int) * 1099511627776 ≤ (152916096259 : Int) * 20483381524502112851480060887040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P02AtanValue.hi))) = N3.frac (152916096259) 1099511627776 := root129_rup_cert (152916096259 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082P02.g.lo = N3.frac (152916096255) (1099511627776) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (152916096255 : Int) * 1099511627776 = (152916096255 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P02AtanValue.lo))) = q11EdgeS005G006082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082P02.g.hi = N3.frac (152916096259) (1099511627776) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (152916096259 : Int) * 1099511627776 = (152916096259 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P02AtanValue.hi))) = q11EdgeS005G006082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082P02.l.lo = N3.frac (661692835729) (2199023255552) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (661692835729 : Int) * 2199023255552 = (661692835729 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.lo) = q11EdgeS005G006082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082P02.l.hi = N3.frac (661692835731) (2199023255552) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (661692835731 : Int) * 2199023255552 = (661692835731 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P02LogValue.hi) = q11EdgeS005G006082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082P02.a.lo = N3.frac (310009474253) (549755813888) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (310009474253 : Int) * 549755813888 = (310009474253 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082P02AtanValue.lo = q11EdgeS005G006082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082P02.a.hi = N3.frac (155004737127) (274877906944) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (155004737127 : Int) * 274877906944 = (155004737127 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082P02AtanValue.hi = q11EdgeS005G006082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082P02_exact : edge (q11EdgeS005G006082X - pinnedEdge 2) q11EdgeS005G006082Y = q11EdgeS005G006082P02 := by
  rw [q11EdgeS005G006082P02U_exact]
  exact q11EdgeS005G006082P02AtU_exact

end Li2Lean.P0.Q11Data
end
