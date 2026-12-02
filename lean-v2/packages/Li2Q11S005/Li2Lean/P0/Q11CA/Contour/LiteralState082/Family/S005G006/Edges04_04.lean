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

def q11EdgeS005G006082P04U : Rat := ((4397849910385236403771 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082P04LogArgument : Rat := ((132476339804886305978676939108010412943020441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082P04AtanArgument : Rat := ((4397849910385236403771 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082P04U_exact : q11EdgeS005G006082X - pinnedEdge 4 = q11EdgeS005G006082P04U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 32 - (24 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (4397849910385236403771 : Int) * 9314763485464078645000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - pinnedEdge 4) = N3.frac (4397849910385236403771) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082P04U = N3.frac (4397849910385236403771) (9314763485464078645000) := by simp only [q11EdgeS005G006082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4397849910385236403771 : Int) * 9314763485464078645000 = (4397849910385236403771 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - pinnedEdge 4) = q11EdgeS005G006082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082P04LogArgument_exact : q11EdgeS005G006082P04U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082P04LogArgument := by
  have hBridge1 : q11EdgeS005G006082P04U = N3.frac (4397849910385236403771) (9314763485464078645000) := by simp only [q11EdgeS005G006082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4397849910385236403771 : Int) * (4397849910385236403771 : Int) * (86764818790134910858443924638745036025000000 : Int) = (19341083834275431867454439108010412943020441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P04U * q11EdgeS005G006082P04U) = N3.frac (19341083834275431867454439108010412943020441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04U ^ 2) = (q11EdgeS005G006082P04U * q11EdgeS005G006082P04U) := pow_two q11EdgeS005G006082P04U
  have hBridge8 : (q11EdgeS005G006082P04U ^ 2) = N3.frac (19341083834275431867454439108010412943020441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((19341083834275431867454439108010412943020441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (132476339804886305978676939108010412943020441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082P04U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (132476339804886305978676939108010412943020441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082P04LogArgument = N3.frac (132476339804886305978676939108010412943020441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132476339804886305978676939108010412943020441 : Int) * 86764818790134910858443924638745036025000000 = (132476339804886305978676939108010412943020441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082P04U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082P04AtanArgument_exact : q11EdgeS005G006082P04U / q11EdgeS005G006082Y = q11EdgeS005G006082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G006082P04U = N3.frac (4397849910385236403771) (9314763485464078645000) := by simp only [q11EdgeS005G006082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4397849910385236403771 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (4397849910385236403771 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P04U / q11EdgeS005G006082Y) = N3.frac (4397849910385236403771) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082P04AtanArgument = N3.frac (4397849910385236403771) (10636505815850000000000) := by simp only [q11EdgeS005G006082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4397849910385236403771 : Int) * 10636505815850000000000 = (4397849910385236403771 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P04U / q11EdgeS005G006082Y) = q11EdgeS005G006082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082P04LogK : Int := 1
def q11EdgeS005G006082P04LogDown : Rat := ((52461959111 : Rat) / 68719476736)
def q11EdgeS005G006082P04LogUp : Rat := ((839391345777 : Rat) / 1099511627776)
def q11EdgeS005G006082P04LogY : Rat := ((-16257517625 : Rat) / 121181435847)
theorem q11EdgeS005G006082P04LogK_exact : logRed q11EdgeS005G006082P04LogArgument = q11EdgeS005G006082P04LogK := by
  have hBridge1 : q11EdgeS005G006082P04LogArgument = N3.frac (132476339804886305978676939108010412943020441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-12222804810419475073494833650491631691850839 : Int) * 132476339804886305978676939108010412943020441 + (18662315740559521954119153370640268920495612 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082P04LogArgument.num = (132476339804886305978676939108010412943020441 : Int) ∧ q11EdgeS005G006082P04LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (-12222804810419475073494833650491631691850839) (18662315740559521954119153370640268920495612) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 132476339804886305978676939108010412943020441 := by decide +kernel
  have hInt6 : (132476339804886305978676939108010412943020441 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 132476339804886305978676939108010412943020441 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (132476339804886305978676939108010412943020441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (132476339804886305978676939108010412943020441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P04LogArgument / pow2z (1 : Int)) = N3.frac (132476339804886305978676939108010412943020441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (132476339804886305978676939108010412943020441 : Int) * 3 ≤ (4 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (173529637580269821716887849277490072050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 173529637580269821716887849277490072050000000 ≤ (132476339804886305978676939108010412943020441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 132476339804886305978676939108010412943020441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G006082P04LogDown_exact : rdn (q11EdgeS005G006082P04LogArgument / pow2z q11EdgeS005G006082P04LogK) = q11EdgeS005G006082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P04LogArgument = N3.frac (132476339804886305978676939108010412943020441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132476339804886305978676939108010412943020441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (132476339804886305978676939108010412943020441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P04LogArgument / pow2z q11EdgeS005G006082P04LogK) = N3.frac (132476339804886305978676939108010412943020441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : (839391345776 : Int) * 173529637580269821716887849277490072050000000 ≤ (132476339804886305978676939108010412943020441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (132476339804886305978676939108010412943020441 : Int) * 1099511627776 < ((839391345776 : Int)+1) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082P04LogArgument / pow2z q11EdgeS005G006082P04LogK)) = N3.frac (839391345776) 1099511627776 := root129_rdn_cert (839391345776 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P04LogDown = N3.frac (52461959111) (68719476736) := by simp only [q11EdgeS005G006082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (839391345776 : Int) * 68719476736 = (52461959111 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082P04LogArgument / pow2z q11EdgeS005G006082P04LogK)) = q11EdgeS005G006082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P04LogUp_exact : rup (q11EdgeS005G006082P04LogArgument / pow2z q11EdgeS005G006082P04LogK) = q11EdgeS005G006082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P04LogArgument = N3.frac (132476339804886305978676939108010412943020441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132476339804886305978676939108010412943020441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (132476339804886305978676939108010412943020441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P04LogArgument / pow2z q11EdgeS005G006082P04LogK) = N3.frac (132476339804886305978676939108010412943020441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : ((839391345777 : Int)-1) * 173529637580269821716887849277490072050000000 < (132476339804886305978676939108010412943020441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (132476339804886305978676939108010412943020441 : Int) * 1099511627776 ≤ (839391345777 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082P04LogArgument / pow2z q11EdgeS005G006082P04LogK)) = N3.frac (839391345777) 1099511627776 := root129_rup_cert (839391345777 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P04LogUp = N3.frac (839391345777) (1099511627776) := by simp only [q11EdgeS005G006082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (839391345777 : Int) * 1099511627776 = (839391345777 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082P04LogArgument / pow2z q11EdgeS005G006082P04LogK)) = q11EdgeS005G006082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P04LogY_exact : logCoordinate q11EdgeS005G006082P04LogDown = q11EdgeS005G006082P04LogY := by
  have hBridge1 : q11EdgeS005G006082P04LogDown = N3.frac (52461959111) (68719476736) := by simp only [q11EdgeS005G006082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((52461959111 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-16257517625 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082P04LogDown - (1 : Rat)) = N3.frac (-16257517625) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((52461959111 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (121181435847 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P04LogDown + (1 : Rat)) = N3.frac (121181435847) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-16257517625 : Int) * 68719476736 * (121181435847 : Int) = (-16257517625 : Int) * 68719476736 * (121181435847 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082P04LogDown - (1 : Rat)) / (q11EdgeS005G006082P04LogDown + (1 : Rat))) = N3.frac (-16257517625) (121181435847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082P04LogDown = ((q11EdgeS005G006082P04LogDown - (1 : Rat)) / (q11EdgeS005G006082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082P04LogDown = N3.frac (-16257517625) (121181435847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-16257517625 : Int) * 121181435847 = (-16257517625 : Int) * 121181435847 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082P04LogDown = q11EdgeS005G006082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082P04LogH0 : Rat := ((52902690983746574483092598425363319526470976015048409342282384249346054459824797019915724090009870924040829245148 : Rat) / 52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773)
def q11EdgeS005G006082P04LogH1 : Rat := ((1206656238844429417139556848047110913974373915090141797205708145615996164636404929190553999 : Rat) / 3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997)
def q11EdgeS005G006082P04LogH2 : Rat := ((247020685118997694012814535325806206384411179557244242979386298829408 : Rat) / 1219206568302785425115162099271390219755404660097328893502508575787665)
def q11EdgeS005G006082P04LogH3 : Rat := ((2405818166015166938131368484687834963975813591 : Rat) / 16604855526766246530528225079736684856754382637)
def q11EdgeS005G006082P04LogH4 : Rat := ((18212567360810112605236 : Rat) / 161534344333346342681499)
def q11EdgeS005G006082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P04LogP1 : Rat := ((264306879327185640625 : Rat) / 14684940393940576607409)
def q11EdgeS005G006082P04LogP2 : Rat := ((69858126459675472161469162181191650390625 : Rat) / 215647474373587617279587338697879024113693281)
def q11EdgeS005G006082P04LogP3 : Rat := ((18463983400200719258420480899605238885040437068332672119140625 : Rat) / 3166770307279962143156265192912701869494557558694360762344178118929)
def q11EdgeS005G006082P04LogP4 : Rat := ((4880157832456010318032349860405852990512394104535034432772796983778476715087890625 : Rat) / 46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961)
def q11EdgeS005G006082P04LogP5 : Rat := ((1289859287320570558714158965676981055806165829788024409178481745526303884149681218899786472320556640625 : Rat) / 682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049)
def q11EdgeS005G006082P04LogP6 : Rat := ((340918683002887714111112427321357262445362952987647206009962938388728271900071775936257609260723707848228514194488525390625 : Rat) / 10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041)
theorem q11EdgeS005G006082P04LogH6_exact : hsum (q11EdgeS005G006082P04LogY ^ 2) 6 0 = q11EdgeS005G006082P04LogH6 := by
  have hBridge1 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge8 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082P04LogH5_exact : hsum (q11EdgeS005G006082P04LogY ^ 2) 5 1 = q11EdgeS005G006082P04LogH5 := by
  have hBridge1 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge8 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (264306879327185640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14684940393940576607409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH6)) = q11EdgeS005G006082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 5 0 q11EdgeS005G006082P04LogH6 q11EdgeS005G006082P04LogH5 q11EdgeS005G006082P04LogH6_exact hBridge32
theorem q11EdgeS005G006082P04LogH4_exact : hsum (q11EdgeS005G006082P04LogY ^ 2) 4 2 = q11EdgeS005G006082P04LogH4 := by
  have hBridge1 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge8 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P04LogH4 = N3.frac (18212567360810112605236) (161534344333346342681499) := by simp only [q11EdgeS005G006082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (161534344333346342681499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (264306879327185640625 : Int) * (1 : Int) * (161534344333346342681499 : Int) = (264306879327185640625 : Int) * 14684940393940576607409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH5) = N3.frac (264306879327185640625) (161534344333346342681499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (161534344333346342681499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (161534344333346342681499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 161534344333346342681499 + (264306879327185640625 : Int) * 9) * (161534344333346342681499 : Int) = (18212567360810112605236 : Int) * 9 * 161534344333346342681499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH5)) = N3.frac (18212567360810112605236) (161534344333346342681499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161534344333346342681499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (161534344333346342681499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18212567360810112605236 : Int) * 161534344333346342681499 = (18212567360810112605236 : Int) * 161534344333346342681499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH5)) = q11EdgeS005G006082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 4 1 q11EdgeS005G006082P04LogH5 q11EdgeS005G006082P04LogH4 q11EdgeS005G006082P04LogH5_exact hBridge32
theorem q11EdgeS005G006082P04LogH3_exact : hsum (q11EdgeS005G006082P04LogY ^ 2) 3 3 = q11EdgeS005G006082P04LogH3 := by
  have hBridge1 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge8 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P04LogH3 = N3.frac (2405818166015166938131368484687834963975813591) (16604855526766246530528225079736684856754382637) := by simp only [q11EdgeS005G006082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P04LogH4 = N3.frac (18212567360810112605236) (161534344333346342681499) := by simp only [q11EdgeS005G006082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (161534344333346342681499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2372122218109463790075460725676669265250626091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (264306879327185640625 : Int) * (18212567360810112605236 : Int) * (2372122218109463790075460725676669265250626091 : Int) = (4813706843671878293701108430166528389312500 : Int) * 14684940393940576607409 * 161534344333346342681499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH4) = N3.frac (4813706843671878293701108430166528389312500) (2372122218109463790075460725676669265250626091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2372122218109463790075460725676669265250626091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16604855526766246530528225079736684856754382637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2372122218109463790075460725676669265250626091 + (4813706843671878293701108430166528389312500 : Int) * 7) * (16604855526766246530528225079736684856754382637 : Int) = (2405818166015166938131368484687834963975813591 : Int) * 7 * 2372122218109463790075460725676669265250626091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH4)) = N3.frac (2405818166015166938131368484687834963975813591) (16604855526766246530528225079736684856754382637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16604855526766246530528225079736684856754382637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16604855526766246530528225079736684856754382637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2405818166015166938131368484687834963975813591 : Int) * 16604855526766246530528225079736684856754382637 = (2405818166015166938131368484687834963975813591 : Int) * 16604855526766246530528225079736684856754382637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH4)) = q11EdgeS005G006082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 3 2 q11EdgeS005G006082P04LogH4 q11EdgeS005G006082P04LogH3 q11EdgeS005G006082P04LogH4_exact hBridge32
theorem q11EdgeS005G006082P04LogH2_exact : hsum (q11EdgeS005G006082P04LogY ^ 2) 2 4 = q11EdgeS005G006082P04LogH2 := by
  have hBridge1 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge8 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P04LogH2 = N3.frac (247020685118997694012814535325806206384411179557244242979386298829408) (1219206568302785425115162099271390219755404660097328893502508575787665) := by simp only [q11EdgeS005G006082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P04LogH3 = N3.frac (2405818166015166938131368484687834963975813591) (16604855526766246530528225079736684856754382637) := by simp only [q11EdgeS005G006082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16604855526766246530528225079736684856754382637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (243841313660557085023032419854278043951080932019465778700501715157533 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (264306879327185640625 : Int) * (2405818166015166938131368484687834963975813591 : Int) * (243841313660557085023032419854278043951080932019465778700501715157533 : Int) = (635874291688121797956423094305632486666049507555692855776916734375 : Int) * 14684940393940576607409 * 16604855526766246530528225079736684856754382637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH3) = N3.frac (635874291688121797956423094305632486666049507555692855776916734375) (243841313660557085023032419854278043951080932019465778700501715157533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (243841313660557085023032419854278043951080932019465778700501715157533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1219206568302785425115162099271390219755404660097328893502508575787665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 243841313660557085023032419854278043951080932019465778700501715157533 + (635874291688121797956423094305632486666049507555692855776916734375 : Int) * 5) * (1219206568302785425115162099271390219755404660097328893502508575787665 : Int) = (247020685118997694012814535325806206384411179557244242979386298829408 : Int) * 5 * 243841313660557085023032419854278043951080932019465778700501715157533 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH3)) = N3.frac (247020685118997694012814535325806206384411179557244242979386298829408) (1219206568302785425115162099271390219755404660097328893502508575787665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1219206568302785425115162099271390219755404660097328893502508575787665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1219206568302785425115162099271390219755404660097328893502508575787665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (247020685118997694012814535325806206384411179557244242979386298829408 : Int) * 1219206568302785425115162099271390219755404660097328893502508575787665 = (247020685118997694012814535325806206384411179557244242979386298829408 : Int) * 1219206568302785425115162099271390219755404660097328893502508575787665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH3)) = q11EdgeS005G006082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 2 3 q11EdgeS005G006082P04LogH3 q11EdgeS005G006082P04LogH2 q11EdgeS005G006082P04LogH3_exact hBridge32
theorem q11EdgeS005G006082P04LogH1_exact : hsum (q11EdgeS005G006082P04LogY ^ 2) 1 5 = q11EdgeS005G006082P04LogH1 := by
  have hBridge1 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge8 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P04LogH1 = N3.frac (1206656238844429417139556848047110913974373915090141797205708145615996164636404929190553999) (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997) := by simp only [q11EdgeS005G006082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P04LogH2 = N3.frac (247020685118997694012814535325806206384411179557244242979386298829408) (1219206568302785425115162099271390219755404660097328893502508575787665) := by simp only [q11EdgeS005G006082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1219206568302785425115162099271390219755404660097328893502508575787665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (264306879327185640625 : Int) * (247020685118997694012814535325806206384411179557244242979386298829408 : Int) * (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 : Int) = (13057853282613129044201932142255907453635837970393672899889623095553169349895908813900000 : Int) * 14684940393940576607409 * 1219206568302785425115162099271390219755404660097328893502508575787665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH2) = N3.frac (13057853282613129044201932142255907453635837970393672899889623095553169349895908813900000) (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 + (13057853282613129044201932142255907453635837970393672899889623095553169349895908813900000 : Int) * 3) * (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 : Int) = (1206656238844429417139556848047110913974373915090141797205708145615996164636404929190553999 : Int) * 3 * 3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH2)) = N3.frac (1206656238844429417139556848047110913974373915090141797205708145615996164636404929190553999) (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1206656238844429417139556848047110913974373915090141797205708145615996164636404929190553999 : Int) * 3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 = (1206656238844429417139556848047110913974373915090141797205708145615996164636404929190553999 : Int) * 3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH2)) = q11EdgeS005G006082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 1 4 q11EdgeS005G006082P04LogH2 q11EdgeS005G006082P04LogH1 q11EdgeS005G006082P04LogH2_exact hBridge32
theorem q11EdgeS005G006082P04LogH0_exact : hsum (q11EdgeS005G006082P04LogY ^ 2) 0 6 = q11EdgeS005G006082P04LogH0 := by
  have hBridge1 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge8 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P04LogH0 = N3.frac (52902690983746574483092598425363319526470976015048409342282384249346054459824797019915724090009870924040829245148) (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773) := by simp only [q11EdgeS005G006082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P04LogH1 = N3.frac (1206656238844429417139556848047110913974373915090141797205708145615996164636404929190553999) (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997) := by simp only [q11EdgeS005G006082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (264306879327185640625 : Int) * (1206656238844429417139556848047110913974373915090141797205708145615996164636404929190553999 : Int) * (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 : Int) = (318927544909650300300413026509810392996304020045621176328949039493479933281168846988676440710778293861470609375 : Int) * 14684940393940576607409 * 3580795156685448864286064747714565019562214231359244372917455567561328985859527061129961997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH1) = N3.frac (318927544909650300300413026509810392996304020045621176328949039493479933281168846988676440710778293861470609375) (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 + (318927544909650300300413026509810392996304020045621176328949039493479933281168846988676440710778293861470609375 : Int) * 1) * (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 : Int) = (52902690983746574483092598425363319526470976015048409342282384249346054459824797019915724090009870924040829245148 : Int) * 1 * 52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH1)) = N3.frac (52902690983746574483092598425363319526470976015048409342282384249346054459824797019915724090009870924040829245148) (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52902690983746574483092598425363319526470976015048409342282384249346054459824797019915724090009870924040829245148 : Int) * 52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 = (52902690983746574483092598425363319526470976015048409342282384249346054459824797019915724090009870924040829245148 : Int) * 52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P04LogY ^ 2) * q11EdgeS005G006082P04LogH1)) = q11EdgeS005G006082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 0 5 q11EdgeS005G006082P04LogH1 q11EdgeS005G006082P04LogH0 q11EdgeS005G006082P04LogH1_exact hBridge32
theorem q11EdgeS005G006082P04LogP0_exact : (q11EdgeS005G006082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P04LogP0 := by
  have hBridge1 : q11EdgeS005G006082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082P04LogP1_exact : (q11EdgeS005G006082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P04LogP1 := by
  have hBridge1 : q11EdgeS005G006082P04LogP1 = N3.frac (264306879327185640625) (14684940393940576607409) := by simp only [q11EdgeS005G006082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge10 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (264306879327185640625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 1 * 14684940393940576607409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P04LogP0 * (q11EdgeS005G006082P04LogY ^ 2)) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (264306879327185640625 : Int) * 14684940393940576607409 = (264306879327185640625 : Int) * 14684940393940576607409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P04LogP0 * (q11EdgeS005G006082P04LogY ^ 2)) = q11EdgeS005G006082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 0 q11EdgeS005G006082P04LogP0 q11EdgeS005G006082P04LogP1 q11EdgeS005G006082P04LogP0_exact hBridge19
theorem q11EdgeS005G006082P04LogP2_exact : (q11EdgeS005G006082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P04LogP2 := by
  have hBridge1 : q11EdgeS005G006082P04LogP2 = N3.frac (69858126459675472161469162181191650390625) (215647474373587617279587338697879024113693281) := by simp only [q11EdgeS005G006082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P04LogP1 = N3.frac (264306879327185640625) (14684940393940576607409) := by simp only [q11EdgeS005G006082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge10 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge9.trans hBridge8
  have hInt11 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (215647474373587617279587338697879024113693281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (264306879327185640625 : Int) * (264306879327185640625 : Int) * (215647474373587617279587338697879024113693281 : Int) = (69858126459675472161469162181191650390625 : Int) * 14684940393940576607409 * 14684940393940576607409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P04LogP1 * (q11EdgeS005G006082P04LogY ^ 2)) = N3.frac (69858126459675472161469162181191650390625) (215647474373587617279587338697879024113693281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (215647474373587617279587338697879024113693281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (215647474373587617279587338697879024113693281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69858126459675472161469162181191650390625 : Int) * 215647474373587617279587338697879024113693281 = (69858126459675472161469162181191650390625 : Int) * 215647474373587617279587338697879024113693281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P04LogP1 * (q11EdgeS005G006082P04LogY ^ 2)) = q11EdgeS005G006082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 1 q11EdgeS005G006082P04LogP1 q11EdgeS005G006082P04LogP2 q11EdgeS005G006082P04LogP1_exact hBridge19
theorem q11EdgeS005G006082P04LogP3_exact : (q11EdgeS005G006082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P04LogP3 := by
  have hBridge1 : q11EdgeS005G006082P04LogP3 = N3.frac (18463983400200719258420480899605238885040437068332672119140625) (3166770307279962143156265192912701869494557558694360762344178118929) := by simp only [q11EdgeS005G006082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P04LogP2 = N3.frac (69858126459675472161469162181191650390625) (215647474373587617279587338697879024113693281) := by simp only [q11EdgeS005G006082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge10 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge9.trans hBridge8
  have hInt11 : (215647474373587617279587338697879024113693281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3166770307279962143156265192912701869494557558694360762344178118929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69858126459675472161469162181191650390625 : Int) * (264306879327185640625 : Int) * (3166770307279962143156265192912701869494557558694360762344178118929 : Int) = (18463983400200719258420480899605238885040437068332672119140625 : Int) * 215647474373587617279587338697879024113693281 * 14684940393940576607409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P04LogP2 * (q11EdgeS005G006082P04LogY ^ 2)) = N3.frac (18463983400200719258420480899605238885040437068332672119140625) (3166770307279962143156265192912701869494557558694360762344178118929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3166770307279962143156265192912701869494557558694360762344178118929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3166770307279962143156265192912701869494557558694360762344178118929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18463983400200719258420480899605238885040437068332672119140625 : Int) * 3166770307279962143156265192912701869494557558694360762344178118929 = (18463983400200719258420480899605238885040437068332672119140625 : Int) * 3166770307279962143156265192912701869494557558694360762344178118929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P04LogP2 * (q11EdgeS005G006082P04LogY ^ 2)) = q11EdgeS005G006082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 2 q11EdgeS005G006082P04LogP2 q11EdgeS005G006082P04LogP3 q11EdgeS005G006082P04LogP2_exact hBridge19
theorem q11EdgeS005G006082P04LogP4_exact : (q11EdgeS005G006082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P04LogP4 := by
  have hBridge1 : q11EdgeS005G006082P04LogP4 = N3.frac (4880157832456010318032349860405852990512394104535034432772796983778476715087890625) (46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961) := by simp only [q11EdgeS005G006082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P04LogP3 = N3.frac (18463983400200719258420480899605238885040437068332672119140625) (3166770307279962143156265192912701869494557558694360762344178118929) := by simp only [q11EdgeS005G006082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge10 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge9.trans hBridge8
  have hInt11 : (3166770307279962143156265192912701869494557558694360762344178118929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18463983400200719258420480899605238885040437068332672119140625 : Int) * (264306879327185640625 : Int) * (46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961 : Int) = (4880157832456010318032349860405852990512394104535034432772796983778476715087890625 : Int) * 3166770307279962143156265192912701869494557558694360762344178118929 * 14684940393940576607409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P04LogP3 * (q11EdgeS005G006082P04LogY ^ 2)) = N3.frac (4880157832456010318032349860405852990512394104535034432772796983778476715087890625) (46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4880157832456010318032349860405852990512394104535034432772796983778476715087890625 : Int) * 46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961 = (4880157832456010318032349860405852990512394104535034432772796983778476715087890625 : Int) * 46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P04LogP3 * (q11EdgeS005G006082P04LogY ^ 2)) = q11EdgeS005G006082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 3 q11EdgeS005G006082P04LogP3 q11EdgeS005G006082P04LogP4 q11EdgeS005G006082P04LogP3_exact hBridge19
theorem q11EdgeS005G006082P04LogP5_exact : (q11EdgeS005G006082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P04LogP5 := by
  have hBridge1 : q11EdgeS005G006082P04LogP5 = N3.frac (1289859287320570558714158965676981055806165829788024409178481745526303884149681218899786472320556640625) (682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049) := by simp only [q11EdgeS005G006082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P04LogP4 = N3.frac (4880157832456010318032349860405852990512394104535034432772796983778476715087890625) (46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961) := by simp only [q11EdgeS005G006082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge10 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge9.trans hBridge8
  have hInt11 : (46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4880157832456010318032349860405852990512394104535034432772796983778476715087890625 : Int) * (264306879327185640625 : Int) * (682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049 : Int) = (1289859287320570558714158965676981055806165829788024409178481745526303884149681218899786472320556640625 : Int) * 46503833203707128107611230489799545708600184822847329518408513864432843972201650144544961 * 14684940393940576607409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P04LogP4 * (q11EdgeS005G006082P04LogY ^ 2)) = N3.frac (1289859287320570558714158965676981055806165829788024409178481745526303884149681218899786472320556640625) (682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1289859287320570558714158965676981055806165829788024409178481745526303884149681218899786472320556640625 : Int) * 682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049 = (1289859287320570558714158965676981055806165829788024409178481745526303884149681218899786472320556640625 : Int) * 682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P04LogP4 * (q11EdgeS005G006082P04LogY ^ 2)) = q11EdgeS005G006082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 4 q11EdgeS005G006082P04LogP4 q11EdgeS005G006082P04LogP5 q11EdgeS005G006082P04LogP4_exact hBridge19
theorem q11EdgeS005G006082P04LogP6_exact : (q11EdgeS005G006082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P04LogP6 := by
  have hBridge1 : q11EdgeS005G006082P04LogP6 = N3.frac (340918683002887714111112427321357262445362952987647206009962938388728271900071775936257609260723707848228514194488525390625) (10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041) := by simp only [q11EdgeS005G006082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P04LogP5 = N3.frac (1289859287320570558714158965676981055806165829788024409178481745526303884149681218899786472320556640625) (682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049) := by simp only [q11EdgeS005G006082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge10 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge9.trans hBridge8
  have hInt11 : (682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1289859287320570558714158965676981055806165829788024409178481745526303884149681218899786472320556640625 : Int) * (264306879327185640625 : Int) * (10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041 : Int) = (340918683002887714111112427321357262445362952987647206009962938388728271900071775936257609260723707848228514194488525390625 : Int) * 682906018686193820555742667517578040694476259675360885272122535192890578266800365882169449990897306885446216049 * 14684940393940576607409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P04LogP5 * (q11EdgeS005G006082P04LogY ^ 2)) = N3.frac (340918683002887714111112427321357262445362952987647206009962938388728271900071775936257609260723707848228514194488525390625) (10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (340918683002887714111112427321357262445362952987647206009962938388728271900071775936257609260723707848228514194488525390625 : Int) * 10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041 = (340918683002887714111112427321357262445362952987647206009962938388728271900071775936257609260723707848228514194488525390625 : Int) * 10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P04LogP5 * (q11EdgeS005G006082P04LogY ^ 2)) = q11EdgeS005G006082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04LogY ^ 2) 5 q11EdgeS005G006082P04LogP5 q11EdgeS005G006082P04LogP6 q11EdgeS005G006082P04LogP5_exact hBridge19
def q11EdgeS005G006082P04LogPositive : QI := ⟨((465316439017 : Rat) / 1099511627776), ((454410585 : Rat) / 1073741824)⟩
theorem q11EdgeS005G006082P04LogPositive_exact : logPos q11EdgeS005G006082P04LogArgument q11EdgeS005G006082P04LogK = q11EdgeS005G006082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082P04LogArgument q11EdgeS005G006082P04LogK q11EdgeS005G006082P04LogDown q11EdgeS005G006082P04LogUp q11EdgeS005G006082P04LogY q11EdgeS005G006082P04LogH0 q11EdgeS005G006082P04LogP6 q11EdgeS005G006082P04LogPositive
    q11EdgeS005G006082P04LogDown_exact q11EdgeS005G006082P04LogUp_exact q11EdgeS005G006082P04LogY_exact q11EdgeS005G006082P04LogH0_exact q11EdgeS005G006082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P04LogDown = N3.frac (52461959111) (68719476736) := by simp only [q11EdgeS005G006082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P04LogUp = N3.frac (839391345777) (1099511627776) := by simp only [q11EdgeS005G006082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P04LogY = N3.frac (-16257517625) (121181435847) := by simp only [q11EdgeS005G006082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082P04LogH0 = N3.frac (52902690983746574483092598425363319526470976015048409342282384249346054459824797019915724090009870924040829245148) (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773) := by simp only [q11EdgeS005G006082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P04LogP6 = N3.frac (340918683002887714111112427321357262445362952987647206009962938388728271900071775936257609260723707848228514194488525390625) (10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041) := by simp only [q11EdgeS005G006082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (52461959111 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (121181435847 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-16257517625 : Int) * 1 < (0 : Int) * 121181435847 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G006082P04LogY) = N3.frac (16257517625) (121181435847) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16257517625) (121181435847))
  have hInt18 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-16257517625 : Int) * (52902690983746574483092598425363319526470976015048409342282384249346054459824797019915724090009870924040829245148 : Int) * (6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 : Int) = (-860066431078188523192253183407391414230108546615601780110370519660765875104811491963327360407972562971568817672609055733500 : Int) * 121181435847 * 52583763438836924182792185398853509133474671995002788165953435209852574526543628172927047649299092630179358635773 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0) = N3.frac (-860066431078188523192253183407391414230108546615601780110370519660765875104811491963327360407972562971568817672609055733500) (6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-860066431078188523192253183407391414230108546615601780110370519660765875104811491963327360407972562971568817672609055733500 : Int) * (6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 : Int) = (-1720132862156377046384506366814782828460217093231203560220741039321531750209622983926654720815945125943137635345218111467000 : Int) * 1 * 6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) = N3.frac (-1720132862156377046384506366814782828460217093231203560220741039321531750209622983926654720815945125943137635345218111467000) (6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1215260053116836448043045599505488812200627742361844254033647916468687354489912711573614491441451621849580206472983779847757272144339585270498727 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16257517625 : Int) * (340918683002887714111112427321357262445362952987647206009962938388728271900071775936257609260723707848228514194488525390625 : Int) * (1215260053116836448043045599505488812200627742361844254033647916468687354489912711573614491441451621849580206472983779847757272144339585270498727 : Int) = (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625 : Int) * 121181435847 * 10028434179070025853141066549467791372510223615075071953596373667076634787135529851332596510040852196914307836728992705345504868107041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) = N3.frac (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625) (1215260053116836448043045599505488812200627742361844254033647916468687354489912711573614491441451621849580206472983779847757272144339585270498727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (121181435847 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-16257517625 : Int) * (-16257517625 : Int) * (14684940393940576607409 : Int) = (264306879327185640625 : Int) * 121181435847 * 121181435847 := by decide +kernel
  have hBridge37 : (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) = N3.frac (264306879327185640625) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G006082P04LogY ^ 2) = (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogY) := pow_two q11EdgeS005G006082P04LogY
  have hBridge39 : (q11EdgeS005G006082P04LogY ^ 2) = N3.frac (264306879327185640625) (14684940393940576607409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 14684940393940576607409 - (264306879327185640625 : Int) * 1) * (14684940393940576607409 : Int) = (14420633514613390966784 : Int) * 1 * 14684940393940576607409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2)) = N3.frac (14420633514613390966784) (14684940393940576607409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1215260053116836448043045599505488812200627742361844254033647916468687354489912711573614491441451621849580206472983779847757272144339585270498727 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (14684940393940576607409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1193387196735149137922080714500957008485510460365580904818640069852936648931679943815153823549327133464708151246431979139481328793211786705764352 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (14420633514613390966784 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625 : Int) * 14684940393940576607409 * (1193387196735149137922080714500957008485510460365580904818640069852936648931679943815153823549327133464708151246431979139481328793211786705764352 : Int) = (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625 : Int) * 1215260053116836448043045599505488812200627742361844254033647916468687354489912711573614491441451621849580206472983779847757272144339585270498727 * (14420633514613390966784 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))) = N3.frac (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625) (1193387196735149137922080714500957008485510460365580904818640069852936648931679943815153823549327133464708151246431979139481328793211786705764352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1193387196735149137922080714500957008485510460365580904818640069852936648931679943815153823549327133464708151246431979139481328793211786705764352 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (596693598367574568961040357250478504242755230182790452409320034926468324465839971907576911774663566732354075623215989569740664396605893352882176 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625 : Int) * (596693598367574568961040357250478504242755230182790452409320034926468324465839971907576911774663566732354075623215989569740664396605893352882176 : Int) = (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625 : Int) * 1 * 1193387196735149137922080714500957008485510460365580904818640069852936648931679943815153823549327133464708151246431979139481328793211786705764352 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2)))) = N3.frac (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625) (596693598367574568961040357250478504242755230182790452409320034926468324465839971907576911774663566732354075623215989569740664396605893352882176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G006082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G006082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G006082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((839391345777 : Int) * 68719476736 - (52461959111 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G006082P04LogUp - q11EdgeS005G006082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (839391345776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (52461959111 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (839391345776 : Int) = (1 : Int) * 1099511627776 * (52461959111 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P04LogUp - q11EdgeS005G006082P04LogDown) / q11EdgeS005G006082P04LogDown) = N3.frac (1) (839391345776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (596693598367574568961040357250478504242755230182790452409320034926468324465839971907576911774663566732354075623215989569740664396605893352882176 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (45945407074303241810000107508286844826692152724074864835517642689338060983869677836883422206649094638391263822987631196870031158538653788171927552 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1720132862156377046384506366814782828460217093231203560220741039321531750209622983926654720815945125943137635345218111467000 : Int) * 596693598367574568961040357250478504242755230182790452409320034926468324465839971907576911774663566732354075623215989569740664396605893352882176 - (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625 : Int) * 6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731) * (45945407074303241810000107508286844826692152724074864835517642689338060983869677836883422206649094638391263822987631196870031158538653788171927552 : Int) = (-12402702801226825396929952173784544334588200589039682990181814348039639181249921025097959414313579110104842391695498839787716856724717541195517125 : Int) * 6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 * 596693598367574568961040357250478504242755230182790452409320034926468324465839971907576911774663566732354075623215989569740664396605893352882176 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))))) = N3.frac (-12402702801226825396929952173784544334588200589039682990181814348039639181249921025097959414313579110104842391695498839787716856724717541195517125) (45945407074303241810000107508286844826692152724074864835517642689338060983869677836883422206649094638391263822987631196870031158538653788171927552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G006082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (45945407074303241810000107508286844826692152724074864835517642689338060983869677836883422206649094638391263822987631196870031158538653788171927552 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (21908477341796513466835073236602232373567654001271660249480077118557959072050894659463606932949588126369125281804862593112006739873244184576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-12402702801226825396929952173784544334588200589039682990181814348039639181249921025097959414313579110104842391695498839787716856724717541195517125 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 45945407074303241810000107508286844826692152724074864835517642689338060983869677836883422206649094638391263822987631196870031158538653788171927552) * (21908477341796513466835073236602232373567654001271660249480077118557959072050894659463606932949588126369125281804862593112006739873244184576000000000000000000000 : Int) = (9271729742052761225242837710508341842490194329192605436862145966395870734897241697108272018123823733572558439198164390409115569698216863667740483191334012936567 : Int) * 45945407074303241810000107508286844826692152724074864835517642689338060983869677836883422206649094638391263822987631196870031158538653788171927552 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))))) + ((q11EdgeS005G006082P04LogK : Rat) * L2.lo)) = N3.frac (9271729742052761225242837710508341842490194329192605436862145966395870734897241697108272018123823733572558439198164390409115569698216863667740483191334012936567) (21908477341796513466835073236602232373567654001271660249480077118557959072050894659463606932949588126369125281804862593112006739873244184576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (596693598367574568961040357250478504242755230182790452409320034926468324465839971907576911774663566732354075623215989569740664396605893352882176 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1720132862156377046384506366814782828460217093231203560220741039321531750209622983926654720815945125943137635345218111467000 : Int) * 596693598367574568961040357250478504242755230182790452409320034926468324465839971907576911774663566732354075623215989569740664396605893352882176 + (5542491497611234938057371495533497233127238807718720858988978396451538981751209136048758959096578900597925894544459879398345947265625 : Int) * 6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731) * (15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184 : Int) = (-4134234266791093902099273997774569708092014005046029404597710445251778836065461340636091069120690076801323080334472750675956678432457421772203625 : Int) * 6372175955757240836151834116244096624408989524561797878718616998472020742316133076084180846924650148079390444624531238754731 * 596693598367574568961040357250478504242755230182790452409320034926468324465839971907576911774663566732354075623215989569740664396605893352882176 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))))) = N3.frac (-4134234266791093902099273997774569708092014005046029404597710445251778836065461340636091069120690076801323080334472750675956678432457421772203625) (15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (839391345776 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4134234266791093902099273997774569708092014005046029404597710445251778836065461340636091069120690076801323080334472750675956678432457421772203625 : Int) * 839391345776 + (1 : Int) * 15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184) * (15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184 : Int) = (-4134234266772848377209717402903591160078890366809429001040110771505073079802269999929903445884046452480995777292977724561771837985936130165352041 : Int) * 15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184 * 839391345776 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))))) + ((q11EdgeS005G006082P04LogUp - q11EdgeS005G006082P04LogDown) / q11EdgeS005G006082P04LogDown)) = N3.frac (-4134234266772848377209717402903591160078890366809429001040110771505073079802269999929903445884046452480995777292977724561771837985936130165352041) (15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G006082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (7302825780598837822278357745534077457855884667090553416493359039519319690683631553154535644316529375456375093934954197704002246624414728192000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4134234266772848377209717402903591160078890366809429001040110771505073079802269999929903445884046452480995777292977724561771837985936130165352041 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184) * (7302825780598837822278357745534077457855884667090553416493359039519319690683631553154535644316529375456375093934954197704002246624414728192000000000000000000000 : Int) = (3090576580828621001940920029070546501131618120507337841830968431467617020624454639366721155960992593925459632540468153701790196389142938291368535830849196384131 : Int) * 15315135691434413936666702502762281608897384241358288278505880896446020327956559278961140735549698212797087940995877065623343719512884596057309184 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))))) + ((q11EdgeS005G006082P04LogUp - q11EdgeS005G006082P04LogDown) / q11EdgeS005G006082P04LogDown)) + ((q11EdgeS005G006082P04LogK : Rat) * L2.hi)) = N3.frac (3090576580828621001940920029070546501131618120507337841830968431467617020624454639366721155960992593925459632540468153701790196389142938291368535830849196384131) (7302825780598837822278357745534077457855884667090553416493359039519319690683631553154535644316529375456375093934954197704002246624414728192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21908477341796513466835073236602232373567654001271660249480077118557959072050894659463606932949588126369125281804862593112006739873244184576000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (465316439017 : Int) * 21908477341796513466835073236602232373567654001271660249480077118557959072050894659463606932949588126369125281804862593112006739873244184576000000000000000000000 ≤ (9271729742052761225242837710508341842490194329192605436862145966395870734897241697108272018123823733572558439198164390409115569698216863667740483191334012936567 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (9271729742052761225242837710508341842490194329192605436862145966395870734897241697108272018123823733572558439198164390409115569698216863667740483191334012936567 : Int) * 1099511627776 < ((465316439017 : Int)+1) * 21908477341796513466835073236602232373567654001271660249480077118557959072050894659463606932949588126369125281804862593112006739873244184576000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))))) + ((q11EdgeS005G006082P04LogK : Rat) * L2.lo))) = N3.frac (465316439017) 1099511627776 := root129_rdn_cert (465316439017 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7302825780598837822278357745534077457855884667090553416493359039519319690683631553154535644316529375456375093934954197704002246624414728192000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((465316439040 : Int)-1) * 7302825780598837822278357745534077457855884667090553416493359039519319690683631553154535644316529375456375093934954197704002246624414728192000000000000000000000 < (3090576580828621001940920029070546501131618120507337841830968431467617020624454639366721155960992593925459632540468153701790196389142938291368535830849196384131 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3090576580828621001940920029070546501131618120507337841830968431467617020624454639366721155960992593925459632540468153701790196389142938291368535830849196384131 : Int) * 1099511627776 ≤ (465316439040 : Int) * 7302825780598837822278357745534077457855884667090553416493359039519319690683631553154535644316529375456375093934954197704002246624414728192000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))))) + ((q11EdgeS005G006082P04LogUp - q11EdgeS005G006082P04LogDown) / q11EdgeS005G006082P04LogDown)) + ((q11EdgeS005G006082P04LogK : Rat) * L2.hi))) = N3.frac (465316439040) 1099511627776 := root129_rup_cert (465316439040 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G006082P04LogPositive.lo = N3.frac (465316439017) (1099511627776) := by simp only [q11EdgeS005G006082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G006082P04LogPositive.hi = N3.frac (454410585) (1073741824) := by simp only [q11EdgeS005G006082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (465316439017 : Int) * 1099511627776 = (465316439017 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))))) + ((q11EdgeS005G006082P04LogK : Rat) * L2.lo))) = q11EdgeS005G006082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1073741824 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (465316439040 : Int) * 1073741824 = (454410585 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G006082P04LogY * q11EdgeS005G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P04LogY) * q11EdgeS005G006082P04LogP6) / ((1 : Rat) - (q11EdgeS005G006082P04LogY ^ 2))))) + ((q11EdgeS005G006082P04LogUp - q11EdgeS005G006082P04LogDown) / q11EdgeS005G006082P04LogDown)) + ((q11EdgeS005G006082P04LogK : Rat) * L2.hi))) = q11EdgeS005G006082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G006082P04LogValue : QI := ⟨((465316439017 : Rat) / 1099511627776), ((454410585 : Rat) / 1073741824)⟩
theorem q11EdgeS005G006082P04LogValue_exact : logI q11EdgeS005G006082P04LogArgument = q11EdgeS005G006082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082P04LogArgument q11EdgeS005G006082P04LogK q11EdgeS005G006082P04LogPositive q11EdgeS005G006082P04LogValue q11EdgeS005G006082P04LogK_exact q11EdgeS005G006082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P04LogArgument = N3.frac (132476339804886305978676939108010412943020441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (132476339804886305978676939108010412943020441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P04LogPositive.lo = N3.frac (465316439017) (1099511627776) := by simp only [q11EdgeS005G006082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082P04LogPositive.hi = N3.frac (454410585) (1073741824) := by simp only [q11EdgeS005G006082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082P04LogValue.lo = N3.frac (465316439017) (1099511627776) := by simp only [q11EdgeS005G006082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082P04LogValue.hi = N3.frac (454410585) (1073741824) := by simp only [q11EdgeS005G006082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (465316439017 : Int) * 1099511627776 = (465316439017 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P04LogPositive.lo = q11EdgeS005G006082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1073741824 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1073741824 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (454410585 : Int) * 1073741824 = (454410585 : Int) * 1073741824 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082P04LogPositive.hi = q11EdgeS005G006082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082P04AtanMagnitude : Rat := ((4397849910385236403771 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P04AtanReduced : Rat := ((4397849910385236403771 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P04AtanRatio : Rat := ((-1840805995079527192458 : Rat) / 25670861542085236403771)
def q11EdgeS005G006082P04AtanDown : Rat := ((-78843773621 : Rat) / 1099511627776)
def q11EdgeS005G006082P04AtanUp : Rat := ((-19710943405 : Rat) / 274877906944)
def q11EdgeS005G006082P04AtanIndex : Nat := 2
theorem q11EdgeS005G006082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082P04AtanArgument = q11EdgeS005G006082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082P04AtanArgument = N3.frac (4397849910385236403771) (10636505815850000000000) := by simp only [q11EdgeS005G006082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (4397849910385236403771 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P04AtanMagnitude = N3.frac (4397849910385236403771) (10636505815850000000000) := by simp only [q11EdgeS005G006082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4397849910385236403771 : Int) * 10636505815850000000000 = (4397849910385236403771 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P04AtanArgument = q11EdgeS005G006082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082P04AtanMagnitude = q11EdgeS005G006082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G006082P04AtanMagnitude = N3.frac (4397849910385236403771) (10636505815850000000000) := by simp only [q11EdgeS005G006082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4397849910385236403771 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P04AtanReduced = N3.frac (4397849910385236403771) (10636505815850000000000) := by simp only [q11EdgeS005G006082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4397849910385236403771 : Int) * 10636505815850000000000 = (4397849910385236403771 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P04AtanMagnitude = q11EdgeS005G006082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P04AtanIndex_exact : atIdx q11EdgeS005G006082P04AtanReduced = q11EdgeS005G006082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G006082P04AtanReduced = N3.frac (4397849910385236403771) (10636505815850000000000) := by simp only [q11EdgeS005G006082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 10636505815850000000000 ≤ (4397849910385236403771 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 10636505815850000000000 ≤ (4397849910385236403771 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (4397849910385236403771 : Int) * 8 < (5 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G006082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G006082P04AtanIndex]
theorem q11EdgeS005G006082P04AtanRatio_exact : (q11EdgeS005G006082P04AtanReduced - (q11EdgeS005G006082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082P04AtanReduced * ((q11EdgeS005G006082P04AtanIndex : Rat) / 4)) = q11EdgeS005G006082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G006082P04AtanReduced = N3.frac (4397849910385236403771) (10636505815850000000000) := by simp only [q11EdgeS005G006082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G006082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G006082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G006082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4397849910385236403771 : Int) * 2 - (1 : Int) * 10636505815850000000000) * (10636505815850000000000 : Int) = (-920402997539763596229 : Int) * 10636505815850000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082P04AtanReduced - ((q11EdgeS005G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-920402997539763596229) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4397849910385236403771 : Int) * (1 : Int) * (21273011631700000000000 : Int) = (4397849910385236403771 : Int) * 10636505815850000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P04AtanReduced * ((q11EdgeS005G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4397849910385236403771) (21273011631700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 21273011631700000000000 + (4397849910385236403771 : Int) * 1) * (21273011631700000000000 : Int) = (25670861542085236403771 : Int) * 1 * 21273011631700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082P04AtanReduced * ((q11EdgeS005G006082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (25670861542085236403771) (21273011631700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (21273011631700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25670861542085236403771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25670861542085236403771 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-920402997539763596229 : Int) * 21273011631700000000000 * (25670861542085236403771 : Int) = (-1840805995079527192458 : Int) * 10636505815850000000000 * (25670861542085236403771 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082P04AtanReduced - ((q11EdgeS005G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P04AtanReduced * ((q11EdgeS005G006082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1840805995079527192458) (25670861542085236403771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082P04AtanRatio = N3.frac (-1840805995079527192458) (25670861542085236403771) := by simp only [q11EdgeS005G006082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (25670861542085236403771 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (25670861542085236403771 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1840805995079527192458 : Int) * 25670861542085236403771 = (-1840805995079527192458 : Int) * 25670861542085236403771 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082P04AtanReduced - ((q11EdgeS005G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P04AtanReduced * ((q11EdgeS005G006082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082P04AtanDown_exact : rdn q11EdgeS005G006082P04AtanRatio = q11EdgeS005G006082P04AtanDown := by
  have hBridge1 : q11EdgeS005G006082P04AtanRatio = N3.frac (-1840805995079527192458) (25670861542085236403771) := by simp only [q11EdgeS005G006082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (25670861542085236403771 : Nat) := by decide +kernel
  have hInt3 : (-78843773621 : Int) * 25670861542085236403771 ≤ (-1840805995079527192458 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1840805995079527192458 : Int) * 1099511627776 < ((-78843773621 : Int)+1) * 25670861542085236403771 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082P04AtanRatio) = N3.frac (-78843773621) 1099511627776 := root129_rdn_cert (-78843773621 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-78843773621 : Int) * 1099511627776 = (-78843773621 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082P04AtanRatio) = q11EdgeS005G006082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082P04AtanUp_exact : rup q11EdgeS005G006082P04AtanRatio = q11EdgeS005G006082P04AtanUp := by
  have hBridge1 : q11EdgeS005G006082P04AtanRatio = N3.frac (-1840805995079527192458) (25670861542085236403771) := by simp only [q11EdgeS005G006082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (25670861542085236403771 : Nat) := by decide +kernel
  have hInt3 : ((-78843773620 : Int)-1) * 25670861542085236403771 < (-1840805995079527192458 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1840805995079527192458 : Int) * 1099511627776 ≤ (-78843773620 : Int) * 25670861542085236403771 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082P04AtanRatio) = N3.frac (-78843773620) 1099511627776 := root129_rup_cert (-78843773620 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P04AtanUp = N3.frac (-19710943405) (274877906944) := by simp only [q11EdgeS005G006082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-78843773620 : Int) * 274877906944 = (-19710943405 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082P04AtanRatio) = q11EdgeS005G006082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082P04AtanH0 : Rat := ((8932206853219214086464048340064148002557414903939050768306812456089355237333433791254257375428299113237998094408099139386493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G006082P04AtanH1 : Rat := ((2459481428108610749291317311315334782418944531554410150503176786327660837354944187421734133809445467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G006082P04AtanH2 : Rat := ((1219945755981761370100870560843681276465176848533443710091790513541362209293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G006082P04AtanH3 : Rat := ((144112434305852597699695083746914868146527619425295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G006082P04AtanH4 : Rat := ((13242236950011725462703167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G006082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P04AtanP1 : Rat := ((6216340638799495451641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G006082P04AtanP2 : Rat := ((38642890937590119176503417151110646569592881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G006082P04AtanP3 : Rat := ((240217373336038195167023805057472913595422553199718265732593367721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G006082P04AtanP4 : Rat := ((1493273020014484559924255844598844998821710555254222108745049097429166734258302085880161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G006082P04AtanP5 : Rat := ((9282693759138892706040498174287277029266848934100282908879055076057400940519481115549145075587289687696794201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G006082P04AtanP6 : Rat := ((57704386452465554054289177969851295620083870857048356777439146226555935674288496659842964951165784851846001666183290558796324733841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G006082P04AtanH6_exact : hsum (-q11EdgeS005G006082P04AtanDown ^ 2) 6 0 = q11EdgeS005G006082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge8 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (-6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082P04AtanH5_exact : hsum (-q11EdgeS005G006082P04AtanDown ^ 2) 5 1 = q11EdgeS005G006082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge8 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (-6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6216340638799495451641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH6)) = q11EdgeS005G006082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P04AtanDown ^ 2) 5 0 q11EdgeS005G006082P04AtanH6 q11EdgeS005G006082P04AtanH5 q11EdgeS005G006082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a2f2044f8e52338 : q11EdgeS005G006082P04AtanH4 = N3.frac (13242236950011725462703167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanH4_exact : hsum (-q11EdgeS005G006082P04AtanDown ^ 2) 4 2 = q11EdgeS005G006082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge8 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (-6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P04AtanH4 = N3.frac (13242236950011725462703167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a2f2044f8e52338
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6216340638799495451641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6216340638799495451641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH5) = N3.frac (-6216340638799495451641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6216340638799495451641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242236950011725462703167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH5)) = N3.frac (13242236950011725462703167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242236950011725462703167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242236950011725462703167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH5)) = q11EdgeS005G006082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P04AtanDown ^ 2) 4 1 q11EdgeS005G006082P04AtanH5 q11EdgeS005G006082P04AtanH4 q11EdgeS005G006082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_559a0afeb7704999 : q11EdgeS005G006082P04AtanH3 = N3.frac (144112434305852597699695083746914868146527619425295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanH3_exact : hsum (-q11EdgeS005G006082P04AtanDown ^ 2) 3 3 = q11EdgeS005G006082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge8 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (-6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P04AtanH3 = N3.frac (144112434305852597699695083746914868146527619425295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_559a0afeb7704999
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P04AtanH4 = N3.frac (13242236950011725462703167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a2f2044f8e52338
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6216340638799495451641 : Int) * (13242236950011725462703167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-82318255700970171781387813142450114201386047047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH4) = N3.frac (-82318255700970171781387813142450114201386047047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-82318255700970171781387813142450114201386047047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144112434305852597699695083746914868146527619425295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH4)) = N3.frac (144112434305852597699695083746914868146527619425295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144112434305852597699695083746914868146527619425295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144112434305852597699695083746914868146527619425295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH4)) = q11EdgeS005G006082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P04AtanDown ^ 2) 3 2 q11EdgeS005G006082P04AtanH4 q11EdgeS005G006082P04AtanH3 q11EdgeS005G006082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cccdc1c429f5acc8 : q11EdgeS005G006082P04AtanH2 = N3.frac (1219945755981761370100870560843681276465176848533443710091790513541362209293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanH2_exact : hsum (-q11EdgeS005G006082P04AtanDown ^ 2) 2 4 = q11EdgeS005G006082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge8 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (-6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P04AtanH2 = N3.frac (1219945755981761370100870560843681276465176848533443710091790513541362209293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cccdc1c429f5acc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P04AtanH3 = N3.frac (144112434305852597699695083746914868146527619425295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_559a0afeb7704999
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6216340638799495451641 : Int) * (144112434305852597699695083746914868146527619425295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-895851981931794060070921434232251000653898400272045577296516790884659095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH3) = N3.frac (-895851981931794060070921434232251000653898400272045577296516790884659095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-895851981931794060070921434232251000653898400272045577296516790884659095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219945755981761370100870560843681276465176848533443710091790513541362209293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH3)) = N3.frac (1219945755981761370100870560843681276465176848533443710091790513541362209293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219945755981761370100870560843681276465176848533443710091790513541362209293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219945755981761370100870560843681276465176848533443710091790513541362209293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH3)) = q11EdgeS005G006082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P04AtanDown ^ 2) 2 3 q11EdgeS005G006082P04AtanH3 q11EdgeS005G006082P04AtanH2 q11EdgeS005G006082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06aab9565d04525e : q11EdgeS005G006082P04AtanH1 = N3.frac (2459481428108610749291317311315334782418944531554410150503176786327660837354944187421734133809445467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanH1_exact : hsum (-q11EdgeS005G006082P04AtanDown ^ 2) 1 5 = q11EdgeS005G006082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge8 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (-6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P04AtanH1 = N3.frac (2459481428108610749291317311315334782418944531554410150503176786327660837354944187421734133809445467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06aab9565d04525e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P04AtanH2 = N3.frac (1219945755981761370100870560843681276465176848533443710091790513541362209293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cccdc1c429f5acc8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6216340638799495451641 : Int) * (1219945755981761370100870560843681276465176848533443710091790513541362209293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7583598380040395874932759310497909947179191767523798785656270707002945921695647854787076602299813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH2) = N3.frac (-7583598380040395874932759310497909947179191767523798785656270707002945921695647854787076602299813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7583598380040395874932759310497909947179191767523798785656270707002945921695647854787076602299813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459481428108610749291317311315334782418944531554410150503176786327660837354944187421734133809445467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH2)) = N3.frac (2459481428108610749291317311315334782418944531554410150503176786327660837354944187421734133809445467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459481428108610749291317311315334782418944531554410150503176786327660837354944187421734133809445467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459481428108610749291317311315334782418944531554410150503176786327660837354944187421734133809445467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH2)) = q11EdgeS005G006082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P04AtanDown ^ 2) 1 4 q11EdgeS005G006082P04AtanH2 q11EdgeS005G006082P04AtanH1 q11EdgeS005G006082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9f813f634ac4149b : q11EdgeS005G006082P04AtanH0 = N3.frac (8932206853219214086464048340064148002557414903939050768306812456089355237333433791254257375428299113237998094408099139386493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanH0_exact : hsum (-q11EdgeS005G006082P04AtanDown ^ 2) 0 6 = q11EdgeS005G006082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge8 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (-6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P04AtanH0 = N3.frac (8932206853219214086464048340064148002557414903939050768306812456089355237333433791254257375428299113237998094408099139386493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f813f634ac4149b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P04AtanH1 = N3.frac (2459481428108610749291317311315334782418944531554410150503176786327660837354944187421734133809445467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06aab9565d04525e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6216340638799495451641 : Int) * (2459481428108610749291317311315334782418944531554410150503176786327660837354944187421734133809445467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15288974351924176693711590926288141995015668214208703651422214323988772954920948137463773687378472687406396477470925161347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH1) = N3.frac (-15288974351924176693711590926288141995015668214208703651422214323988772954920948137463773687378472687406396477470925161347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15288974351924176693711590926288141995015668214208703651422214323988772954920948137463773687378472687406396477470925161347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932206853219214086464048340064148002557414903939050768306812456089355237333433791254257375428299113237998094408099139386493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH1)) = N3.frac (8932206853219214086464048340064148002557414903939050768306812456089355237333433791254257375428299113237998094408099139386493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932206853219214086464048340064148002557414903939050768306812456089355237333433791254257375428299113237998094408099139386493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932206853219214086464048340064148002557414903939050768306812456089355237333433791254257375428299113237998094408099139386493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P04AtanDown ^ 2)) * q11EdgeS005G006082P04AtanH1)) = q11EdgeS005G006082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P04AtanDown ^ 2) 0 5 q11EdgeS005G006082P04AtanH1 q11EdgeS005G006082P04AtanH0 q11EdgeS005G006082P04AtanH1_exact hBridge33
theorem q11EdgeS005G006082P04AtanP0_exact : (q11EdgeS005G006082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G006082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb50ffcd2fe02074 : q11EdgeS005G006082P04AtanP1 = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanP1_exact : (q11EdgeS005G006082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G006082P04AtanP1 = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb50ffcd2fe02074
  have hBridge2 : q11EdgeS005G006082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge10 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6216340638799495451641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P04AtanP0 * (q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6216340638799495451641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6216340638799495451641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P04AtanP0 * (q11EdgeS005G006082P04AtanDown ^ 2)) = q11EdgeS005G006082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04AtanDown ^ 2) 0 q11EdgeS005G006082P04AtanP0 q11EdgeS005G006082P04AtanP1 q11EdgeS005G006082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_968cd3f31b50a611 : q11EdgeS005G006082P04AtanP2 = N3.frac (38642890937590119176503417151110646569592881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanP2_exact : (q11EdgeS005G006082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G006082P04AtanP2 = N3.frac (38642890937590119176503417151110646569592881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_968cd3f31b50a611
  have hBridge2 : q11EdgeS005G006082P04AtanP1 = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb50ffcd2fe02074
  have hBridge3 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge10 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6216340638799495451641 : Int) * (6216340638799495451641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (38642890937590119176503417151110646569592881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P04AtanP1 * (q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (38642890937590119176503417151110646569592881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38642890937590119176503417151110646569592881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (38642890937590119176503417151110646569592881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P04AtanP1 * (q11EdgeS005G006082P04AtanDown ^ 2)) = q11EdgeS005G006082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04AtanDown ^ 2) 1 q11EdgeS005G006082P04AtanP1 q11EdgeS005G006082P04AtanP2 q11EdgeS005G006082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d2909ad1cffb2e9 : q11EdgeS005G006082P04AtanP3 = N3.frac (240217373336038195167023805057472913595422553199718265732593367721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanP3_exact : (q11EdgeS005G006082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G006082P04AtanP3 = N3.frac (240217373336038195167023805057472913595422553199718265732593367721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d2909ad1cffb2e9
  have hBridge2 : q11EdgeS005G006082P04AtanP2 = N3.frac (38642890937590119176503417151110646569592881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_968cd3f31b50a611
  have hBridge3 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge10 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38642890937590119176503417151110646569592881 : Int) * (6216340638799495451641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (240217373336038195167023805057472913595422553199718265732593367721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P04AtanP2 * (q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (240217373336038195167023805057472913595422553199718265732593367721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240217373336038195167023805057472913595422553199718265732593367721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (240217373336038195167023805057472913595422553199718265732593367721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P04AtanP2 * (q11EdgeS005G006082P04AtanDown ^ 2)) = q11EdgeS005G006082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04AtanDown ^ 2) 2 q11EdgeS005G006082P04AtanP2 q11EdgeS005G006082P04AtanP3 q11EdgeS005G006082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad7ef65330d95acb : q11EdgeS005G006082P04AtanP4 = N3.frac (1493273020014484559924255844598844998821710555254222108745049097429166734258302085880161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanP4_exact : (q11EdgeS005G006082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G006082P04AtanP4 = N3.frac (1493273020014484559924255844598844998821710555254222108745049097429166734258302085880161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad7ef65330d95acb
  have hBridge2 : q11EdgeS005G006082P04AtanP3 = N3.frac (240217373336038195167023805057472913595422553199718265732593367721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d2909ad1cffb2e9
  have hBridge3 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge10 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (240217373336038195167023805057472913595422553199718265732593367721 : Int) * (6216340638799495451641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1493273020014484559924255844598844998821710555254222108745049097429166734258302085880161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P04AtanP3 * (q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (1493273020014484559924255844598844998821710555254222108745049097429166734258302085880161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1493273020014484559924255844598844998821710555254222108745049097429166734258302085880161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1493273020014484559924255844598844998821710555254222108745049097429166734258302085880161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P04AtanP3 * (q11EdgeS005G006082P04AtanDown ^ 2)) = q11EdgeS005G006082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04AtanDown ^ 2) 3 q11EdgeS005G006082P04AtanP3 q11EdgeS005G006082P04AtanP4 q11EdgeS005G006082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_45f511e176e4a0c9 : q11EdgeS005G006082P04AtanP5 = N3.frac (9282693759138892706040498174287277029266848934100282908879055076057400940519481115549145075587289687696794201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanP5_exact : (q11EdgeS005G006082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G006082P04AtanP5 = N3.frac (9282693759138892706040498174287277029266848934100282908879055076057400940519481115549145075587289687696794201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45f511e176e4a0c9
  have hBridge2 : q11EdgeS005G006082P04AtanP4 = N3.frac (1493273020014484559924255844598844998821710555254222108745049097429166734258302085880161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad7ef65330d95acb
  have hBridge3 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge10 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1493273020014484559924255844598844998821710555254222108745049097429166734258302085880161 : Int) * (6216340638799495451641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9282693759138892706040498174287277029266848934100282908879055076057400940519481115549145075587289687696794201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P04AtanP4 * (q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (9282693759138892706040498174287277029266848934100282908879055076057400940519481115549145075587289687696794201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9282693759138892706040498174287277029266848934100282908879055076057400940519481115549145075587289687696794201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9282693759138892706040498174287277029266848934100282908879055076057400940519481115549145075587289687696794201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P04AtanP4 * (q11EdgeS005G006082P04AtanDown ^ 2)) = q11EdgeS005G006082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04AtanDown ^ 2) 4 q11EdgeS005G006082P04AtanP4 q11EdgeS005G006082P04AtanP5 q11EdgeS005G006082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f1d52f2879dae8f9 : q11EdgeS005G006082P04AtanP6 = N3.frac (57704386452465554054289177969851295620083870857048356777439146226555935674288496659842964951165784851846001666183290558796324733841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanP6_exact : (q11EdgeS005G006082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G006082P04AtanP6 = N3.frac (57704386452465554054289177969851295620083870857048356777439146226555935674288496659842964951165784851846001666183290558796324733841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f1d52f2879dae8f9
  have hBridge2 : q11EdgeS005G006082P04AtanP5 = N3.frac (9282693759138892706040498174287277029266848934100282908879055076057400940519481115549145075587289687696794201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45f511e176e4a0c9
  have hBridge3 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78843773621 : Int) * (-78843773621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6216340638799495451641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P04AtanDown ^ 2) = (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanDown) := pow_two q11EdgeS005G006082P04AtanDown
  have hBridge10 : (q11EdgeS005G006082P04AtanDown ^ 2) = N3.frac (6216340638799495451641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9282693759138892706040498174287277029266848934100282908879055076057400940519481115549145075587289687696794201 : Int) * (6216340638799495451641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (57704386452465554054289177969851295620083870857048356777439146226555935674288496659842964951165784851846001666183290558796324733841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P04AtanP5 * (q11EdgeS005G006082P04AtanDown ^ 2)) = N3.frac (57704386452465554054289177969851295620083870857048356777439146226555935674288496659842964951165784851846001666183290558796324733841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57704386452465554054289177969851295620083870857048356777439146226555935674288496659842964951165784851846001666183290558796324733841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (57704386452465554054289177969851295620083870857048356777439146226555935674288496659842964951165784851846001666183290558796324733841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P04AtanP5 * (q11EdgeS005G006082P04AtanDown ^ 2)) = q11EdgeS005G006082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P04AtanDown ^ 2) 5 q11EdgeS005G006082P04AtanP5 q11EdgeS005G006082P04AtanP6 q11EdgeS005G006082P04AtanP5_exact hBridge19
def q11EdgeS005G006082P04AtanSeries : QI := ⟨((-11068000744925811558304058373427414371976834593893581846216643782747649919774208290810446532950644841964959525019226623463116227911005630265320544334991261296429 : Rat) / (45045 * 2 ^ 520)), ((-11068000744785160865908208492893421708727986376459245962030463393674333702087725853493794564331594864554010296451778184172099761351568835715005300506598489069779 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G006082P04AtanShifted : QI := ⟨((5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G006082P04AtanPositive : QI := ⟨((5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G006082P04AtanValue : QI := ⟨((215538443721 : Rat) / 549755813888), ((107769221861 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_97188c4c4d1bf3c7 : q11EdgeS005G006082P04AtanSeries.lo = N3.frac (-11068000744925811558304058373427414371976834593893581846216643782747649919774208290810446532950644841964959525019226623463116227911005630265320544334991261296429) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f5b59264346a096 : q11EdgeS005G006082P04AtanSeries.hi = N3.frac (-11068000744785160865908208492893421708727986376459245962030463393674333702087725853493794564331594864554010296451778184172099761351568835715005300506598489069779) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanSeries_exact : atser q11EdgeS005G006082P04AtanRatio = q11EdgeS005G006082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082P04AtanRatio q11EdgeS005G006082P04AtanDown q11EdgeS005G006082P04AtanUp q11EdgeS005G006082P04AtanH0 q11EdgeS005G006082P04AtanP6 q11EdgeS005G006082P04AtanSeries
    q11EdgeS005G006082P04AtanDown_exact q11EdgeS005G006082P04AtanUp_exact q11EdgeS005G006082P04AtanH0_exact q11EdgeS005G006082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P04AtanDown = N3.frac (-78843773621) (1099511627776) := by simp only [q11EdgeS005G006082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P04AtanUp = N3.frac (-19710943405) (274877906944) := by simp only [q11EdgeS005G006082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P04AtanH0 = N3.frac (8932206853219214086464048340064148002557414903939050768306812456089355237333433791254257375428299113237998094408099139386493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f813f634ac4149b
  have hBridge7 : q11EdgeS005G006082P04AtanP6 = N3.frac (57704386452465554054289177969851295620083870857048356777439146226555935674288496659842964951165784851846001666183290558796324733841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f1d52f2879dae8f9
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-78843773621 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-78843773621 : Int) * (8932206853219214086464048340064148002557414903939050768306812456089355237333433791254257375428299113237998094408099139386493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-704248895071160490520705747679218509731876149741141979958008442760012127280167981532242438160738423201211766050741554534713578917101153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanH0) = N3.frac (-704248895071160490520705747679218509731876149741141979958008442760012127280167981532242438160738423201211766050741554534713578917101153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G006082P04AtanDown) = N3.frac (78843773621) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-78843773621) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (78843773621 : Int) * (57704386452465554054289177969851295620083870857048356777439146226555935674288496659842964951165784851846001666183290558796324733841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4549631582396893421156714691925135914903441534886519894010453125190092570797440220893073370019152460899737179322544171910604017561762881808261 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G006082P04AtanDown) * q11EdgeS005G006082P04AtanP6) = N3.frac (4549631582396893421156714691925135914903441534886519894010453125190092570797440220893073370019152460899737179322544171910604017561762881808261) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4549631582396893421156714691925135914903441534886519894010453125190092570797440220893073370019152460899737179322544171910604017561762881808261 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4549631582396893421156714691925135914903441534886519894010453125190092570797440220893073370019152460899737179322544171910604017561762881808261 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G006082P04AtanDown) * q11EdgeS005G006082P04AtanP6) / (13 : Rat)) = N3.frac (4549631582396893421156714691925135914903441534886519894010453125190092570797440220893073370019152460899737179322544171910604017561762881808261) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-704248895071160490520705747679218509731876149741141979958008442760012127280167981532242438160738423201211766050741554534713578917101153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4549631582396893421156714691925135914903441534886519894010453125190092570797440220893073370019152460899737179322544171910604017561762881808261 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11068000744925811558304058373427414371976834593893581846216643782747649919774208290810446532950644841964959525019226623463116227911005630265320544334991261296429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanH0) - (((-q11EdgeS005G006082P04AtanDown) * q11EdgeS005G006082P04AtanP6) / (13 : Rat))) = N3.frac (-11068000744925811558304058373427414371976834593893581846216643782747649919774208290810446532950644841964959525019226623463116227911005630265320544334991261296429) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-704248895071160490520705747679218509731876149741141979958008442760012127280167981532242438160738423201211766050741554534713578917101153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4549631582396893421156714691925135914903441534886519894010453125190092570797440220893073370019152460899737179322544171910604017561762881808261 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11068000744925780029357192362956005755944019552701691565366807019164784427334050723468930906689914052966505292292672588284463522679894289779478841318220330047699 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanH0) + (((-q11EdgeS005G006082P04AtanDown) * q11EdgeS005G006082P04AtanP6) / (13 : Rat))) = N3.frac (-11068000744925780029357192362956005755944019552701691565366807019164784427334050723468930906689914052966505292292672588284463522679894289779478841318220330047699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-19710943405 : Int) * 1099511627776 - (-78843773621 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G006082P04AtanUp - q11EdgeS005G006082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11068000744925780029357192362956005755944019552701691565366807019164784427334050723468930906689914052966505292292672588284463522679894289779478841318220330047699 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11068000744785160865908208492893421708727986376459245962030463393674333702087725853493794564331594864554010296451778184172099761351568835715005300506598489069779 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanH0) + (((-q11EdgeS005G006082P04AtanDown) * q11EdgeS005G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P04AtanUp - q11EdgeS005G006082P04AtanDown)) = N3.frac (-11068000744785160865908208492893421708727986376459245962030463393674333702087725853493794564331594864554010296451778184172099761351568835715005300506598489069779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G006082P04AtanSeries.lo = N3.frac (-11068000744925811558304058373427414371976834593893581846216643782747649919774208290810446532950644841964959525019226623463116227911005630265320544334991261296429) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97188c4c4d1bf3c7
  have hBridge53 : q11EdgeS005G006082P04AtanSeries.hi = N3.frac (-11068000744785160865908208492893421708727986376459245962030463393674333702087725853493794564331594864554010296451778184172099761351568835715005300506598489069779) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5b59264346a096
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11068000744925811558304058373427414371976834593893581846216643782747649919774208290810446532950644841964959525019226623463116227911005630265320544334991261296429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11068000744925811558304058373427414371976834593893581846216643782747649919774208290810446532950644841964959525019226623463116227911005630265320544334991261296429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanH0) - (((-q11EdgeS005G006082P04AtanDown) * q11EdgeS005G006082P04AtanP6) / (13 : Rat))) = q11EdgeS005G006082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11068000744785160865908208492893421708727986376459245962030463393674333702087725853493794564331594864554010296451778184172099761351568835715005300506598489069779 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11068000744785160865908208492893421708727986376459245962030463393674333702087725853493794564331594864554010296451778184172099761351568835715005300506598489069779 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G006082P04AtanDown * q11EdgeS005G006082P04AtanH0) + (((-q11EdgeS005G006082P04AtanDown) * q11EdgeS005G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P04AtanUp - q11EdgeS005G006082P04AtanDown)) = q11EdgeS005G006082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_af663ae265a4e85a : q11EdgeS005G006082P04AtanShifted.lo = N3.frac (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06833163e9f78dfb : q11EdgeS005G006082P04AtanShifted.hi = N3.frac (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanShifted_exact : atanS q11EdgeS005G006082P04AtanReduced = q11EdgeS005G006082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082P04AtanReduced q11EdgeS005G006082P04AtanRatio q11EdgeS005G006082P04AtanIndex q11EdgeS005G006082P04AtanSeries q11EdgeS005G006082P04AtanShifted
    q11EdgeS005G006082P04AtanIndex_exact q11EdgeS005G006082P04AtanRatio_exact q11EdgeS005G006082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P04AtanSeries.lo = N3.frac (-11068000744925811558304058373427414371976834593893581846216643782747649919774208290810446532950644841964959525019226623463116227911005630265320544334991261296429) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97188c4c4d1bf3c7
  have hBridge9 : q11EdgeS005G006082P04AtanSeries.hi = N3.frac (-11068000744785160865908208492893421708727986376459245962030463393674333702087725853493794564331594864554010296451778184172099761351568835715005300506598489069779) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5b59264346a096
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11068000744925811558304058373427414371976834593893581846216643782747649919774208290810446532950644841964959525019226623463116227911005630265320544334991261296429 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G006082P04AtanSeries.lo) = N3.frac (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11068000744785160865908208492893421708727986376459245962030463393674333702087725853493794564331594864554010296451778184172099761351568835715005300506598489069779 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G006082P04AtanSeries.hi) = N3.frac (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082P04AtanShifted.lo = N3.frac (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af663ae265a4e85a
  have hBridge21 : q11EdgeS005G006082P04AtanShifted.hi = N3.frac (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06833163e9f78dfb
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G006082P04AtanSeries.lo) = q11EdgeS005G006082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G006082P04AtanSeries.hi) = q11EdgeS005G006082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ed85bd3bf53e67e7 : q11EdgeS005G006082P04AtanPositive.lo = N3.frac (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50de4b746b349a2e : q11EdgeS005G006082P04AtanPositive.hi = N3.frac (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P04AtanPositive_exact : atanP q11EdgeS005G006082P04AtanMagnitude = q11EdgeS005G006082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082P04AtanMagnitude q11EdgeS005G006082P04AtanReduced q11EdgeS005G006082P04AtanShifted q11EdgeS005G006082P04AtanPositive
    q11EdgeS005G006082P04AtanReduced_exact q11EdgeS005G006082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P04AtanMagnitude = N3.frac (4397849910385236403771) (10636505815850000000000) := by simp only [q11EdgeS005G006082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4397849910385236403771 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P04AtanShifted.lo = N3.frac (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af663ae265a4e85a
  have hBridge10 : q11EdgeS005G006082P04AtanShifted.hi = N3.frac (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06833163e9f78dfb
  have hBridge11 : q11EdgeS005G006082P04AtanPositive.lo = N3.frac (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed85bd3bf53e67e7
  have hBridge12 : q11EdgeS005G006082P04AtanPositive.hi = N3.frac (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50de4b746b349a2e
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082P04AtanShifted.lo = q11EdgeS005G006082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082P04AtanShifted.hi = q11EdgeS005G006082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082P04AtanValue_exact : atanI q11EdgeS005G006082P04AtanArgument = q11EdgeS005G006082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082P04AtanArgument q11EdgeS005G006082P04AtanMagnitude q11EdgeS005G006082P04AtanPositive q11EdgeS005G006082P04AtanValue
    q11EdgeS005G006082P04AtanMagnitude_exact q11EdgeS005G006082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P04AtanArgument = N3.frac (4397849910385236403771) (10636505815850000000000) := by simp only [q11EdgeS005G006082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (4397849910385236403771 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P04AtanPositive.lo = N3.frac (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed85bd3bf53e67e7
  have hBridge10 : q11EdgeS005G006082P04AtanPositive.hi = N3.frac (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50de4b746b349a2e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (431076887442 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13857734700857977260047400577596897743812936918703622704119176972864600688731040183138406354807291579563902393520723056895136110346621361627507219641386757924392176848667148288 rfl
  have hInt13 : (5780951623384282867519368727245252141395148437583045536894266857049962657021848157508600911373719805085659401803877957026157274770677459811683207097581597567273841943392100963 : Int) * 1099511627776 < ((431076887442 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 887253292410193793427012411763022637346927177697362640108308994724433997173816349333283776074743696322266675131871282965883021764319391381211132884957434075607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G006082P04AtanPositive.lo) = N3.frac (431076887442) 1099511627776 := root129_rdn_cert (431076887442 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((431076887444 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2772208153353832077934007831843092154678579091713261332139728082399909920692953404208676964954660229911159177099054390899174500828161925487289215701505738246031576263406125055 rfl
  have hInt17 : (1156190324679539272565276300644559086126520533734368174207049539272327618489513087781020077846779248604200048582711741946641760410921674788864357556508132988814088047953220281 : Int) * 1099511627776 ≤ (431076887444 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 176789445299802132760874766028891921553393727566935736705769111117897016488017902285661061221746825266074636631464477073029325594026225114454454803763100153968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G006082P04AtanPositive.hi) = N3.frac (431076887444) 1099511627776 := root129_rup_cert (431076887444 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082P04AtanValue.lo = N3.frac (215538443721) (549755813888) := by simp only [q11EdgeS005G006082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082P04AtanValue.hi = N3.frac (107769221861) (274877906944) := by simp only [q11EdgeS005G006082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (431076887442 : Int) * 549755813888 = (215538443721 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082P04AtanPositive.lo) = q11EdgeS005G006082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (431076887444 : Int) * 274877906944 = (107769221861 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082P04AtanPositive.hi) = q11EdgeS005G006082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082P04 : EV := ⟨⟨((10371447403 : Rat) / 137438953472), ((2592861851 : Rat) / 34359738368)⟩, ⟨((465316439017 : Rat) / 2199023255552), ((454410585 : Rat) / 2147483648)⟩, ⟨((215538443721 : Rat) / 549755813888), ((107769221861 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G006082P04AtU_exact : edge q11EdgeS005G006082P04U q11EdgeS005G006082Y = q11EdgeS005G006082P04 := by
  refine q11Edge082_exact q11EdgeS005G006082P04U q11EdgeS005G006082Y q11EdgeS005G006082P04LogArgument q11EdgeS005G006082P04AtanArgument q11EdgeS005G006082P04LogValue q11EdgeS005G006082P04AtanValue q11EdgeS005G006082P04
    q11EdgeS005G006082P04LogArgument_exact q11EdgeS005G006082P04AtanArgument_exact q11EdgeS005G006082P04LogValue_exact q11EdgeS005G006082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P04U = N3.frac (4397849910385236403771) (9314763485464078645000) := by simp only [q11EdgeS005G006082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (4397849910385236403771 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082P04LogValue.lo = N3.frac (465316439017) (1099511627776) := by simp only [q11EdgeS005G006082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082P04LogValue.hi = N3.frac (454410585) (1073741824) := by simp only [q11EdgeS005G006082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (465316439017 : Int) * (2199023255552 : Int) = (465316439017 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.lo) = N3.frac (465316439017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1073741824 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (454410585 : Int) * (2147483648 : Int) = (454410585 : Int) * 2 * 1073741824 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.hi) = N3.frac (454410585) (2147483648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082P04AtanValue.lo = N3.frac (215538443721) (549755813888) := by simp only [q11EdgeS005G006082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082P04AtanValue.hi = N3.frac (107769221861) (274877906944) := by simp only [q11EdgeS005G006082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((465316439017 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1733706816535 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1733706816535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4096676304900422570296012177408000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4397849910385236403771 : Int) * (-1733706816535 : Int) * (4096676304900422570296012177408000 : Int) = (-1524916473546544648209042455830697 : Int) * 9314763485464078645000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1524916473546544648209042455830697) (4096676304900422570296012177408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (215538443721 : Int) * (8001320908008637832609398784 : Int) = (3582149859652616273090390625 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082P04AtanValue.lo) = N3.frac (3582149859652616273090390625) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4096676304900422570296012177408000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4096676304900422570296012177408000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1524916473546544648209042455830697 : Int) * 8001320908008637832609398784 + (3582149859652616273090390625 : Int) * 4096676304900422570296012177408000) * (4096676304900422570296012177408000 : Int) = (309144254595594883613237544169303 : Int) * 4096676304900422570296012177408000 * 8001320908008637832609398784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P04AtanValue.lo)) = N3.frac (309144254595594883613237544169303) (4096676304900422570296012177408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((454410585 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (-1693073063 : Int) * 2147483648 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1693073063) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (20003302270021594581523496960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4397849910385236403771 : Int) * (-1693073063 : Int) * (20003302270021594581523496960000 : Int) = (-7445881218390207708111671720573 : Int) * 9314763485464078645000 * 2147483648 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.hi) - (1 : Rat))) = N3.frac (-7445881218390207708111671720573) (20003302270021594581523496960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (107769221861 : Int) * (4000660454004318916304699392 : Int) = (1791074929834617906713828125 : Int) * 1862952697092815729 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082P04AtanValue.hi) = N3.frac (1791074929834617906713828125) (4000660454004318916304699392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (20003302270021594581523496960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (20003302270021594581523496960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-7445881218390207708111671720573 : Int) * 4000660454004318916304699392 + (1791074929834617906713828125 : Int) * 20003302270021594581523496960000) * (20003302270021594581523496960000 : Int) = (1509493430782881825457468904427 : Int) * 20003302270021594581523496960000 * 4000660454004318916304699392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P04AtanValue.hi)) = N3.frac (1509493430782881825457468904427) (20003302270021594581523496960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4096676304900422570296012177408000 : Nat) := by decide +kernel
  have hInt79 : (82971579224 : Int) * 4096676304900422570296012177408000 ≤ (309144254595594883613237544169303 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (309144254595594883613237544169303 : Int) * 1099511627776 < ((82971579224 : Int)+1) * 4096676304900422570296012177408000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P04AtanValue.lo))) = N3.frac (82971579224) 1099511627776 := root129_rdn_cert (82971579224 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20003302270021594581523496960000 : Nat) := by decide +kernel
  have hInt83 : ((82971579232 : Int)-1) * 20003302270021594581523496960000 < (1509493430782881825457468904427 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1509493430782881825457468904427 : Int) * 1099511627776 ≤ (82971579232 : Int) * 20003302270021594581523496960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P04AtanValue.hi))) = N3.frac (82971579232) 1099511627776 := root129_rup_cert (82971579232 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082P04.g.lo = N3.frac (10371447403) (137438953472) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (82971579224 : Int) * 137438953472 = (10371447403 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P04AtanValue.lo))) = q11EdgeS005G006082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082P04.g.hi = N3.frac (2592861851) (34359738368) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (82971579232 : Int) * 34359738368 = (2592861851 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P04AtanValue.hi))) = q11EdgeS005G006082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082P04.l.lo = N3.frac (465316439017) (2199023255552) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (465316439017 : Int) * 2199023255552 = (465316439017 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.lo) = q11EdgeS005G006082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082P04.l.hi = N3.frac (454410585) (2147483648) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (454410585 : Int) * 2147483648 = (454410585 : Int) * 2147483648 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P04LogValue.hi) = q11EdgeS005G006082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082P04.a.lo = N3.frac (215538443721) (549755813888) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (215538443721 : Int) * 549755813888 = (215538443721 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082P04AtanValue.lo = q11EdgeS005G006082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082P04.a.hi = N3.frac (107769221861) (274877906944) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (107769221861 : Int) * 274877906944 = (107769221861 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082P04AtanValue.hi = q11EdgeS005G006082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082P04_exact : edge (q11EdgeS005G006082X - pinnedEdge 4) q11EdgeS005G006082Y = q11EdgeS005G006082P04 := by
  rw [q11EdgeS005G006082P04U_exact]
  exact q11EdgeS005G006082P04AtU_exact

end Li2Lean.P0.Q11Data
end
