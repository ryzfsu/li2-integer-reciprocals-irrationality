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

def q11EdgeS005G006082P07U : Rat := ((113101700417025863987 : Rat) / 1164345435683009830625)
def q11EdgeS005G006082P07LogArgument : Rat := ((1780530369178017576483559089534103823536169 : Rat) / 1355700293595857982163186322480391187890625)
def q11EdgeS005G006082P07AtanArgument : Rat := ((113101700417025863987 : Rat) / 1329563226981250000000)
theorem q11EdgeS005G006082P07U_exact : q11EdgeS005G006082X - pinnedEdge 7 = q11EdgeS005G006082P07U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1164345435683009830625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 32 - (36 : Int) * 9314763485464078645000) * (1164345435683009830625 : Int) = (113101700417025863987 : Int) * 9314763485464078645000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - pinnedEdge 7) = N3.frac (113101700417025863987) (1164345435683009830625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082P07U = N3.frac (113101700417025863987) (1164345435683009830625) := by simp only [q11EdgeS005G006082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1164345435683009830625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1164345435683009830625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (113101700417025863987 : Int) * 1164345435683009830625 = (113101700417025863987 : Int) * 1164345435683009830625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - pinnedEdge 7) = q11EdgeS005G006082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082P07LogArgument_exact : q11EdgeS005G006082P07U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082P07LogArgument := by
  have hBridge1 : q11EdgeS005G006082P07U = N3.frac (113101700417025863987) (1164345435683009830625) := by simp only [q11EdgeS005G006082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1164345435683009830625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1164345435683009830625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113101700417025863987 : Int) * (113101700417025863987 : Int) * (1355700293595857982163186322480391187890625 : Int) = (12791994637222668495707527034103823536169 : Int) * 1164345435683009830625 * 1164345435683009830625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P07U * q11EdgeS005G006082P07U) = N3.frac (12791994637222668495707527034103823536169) (1355700293595857982163186322480391187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07U ^ 2) = (q11EdgeS005G006082P07U * q11EdgeS005G006082P07U) := pow_two q11EdgeS005G006082P07U
  have hBridge8 : (q11EdgeS005G006082P07U ^ 2) = N3.frac (12791994637222668495707527034103823536169) (1355700293595857982163186322480391187890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2127301163170000000 : Int) * (2127301163170000000 : Int) * (3470592751605396434337756985549801441 : Int) = (4525410238824434964448900000000000000 : Int) * 1862952697092815729 * 1862952697092815729 := by decide +kernel
  have hBridge14 : (q11EdgeS005G006082Y * q11EdgeS005G006082Y) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G006082Y ^ 2) = (q11EdgeS005G006082Y * q11EdgeS005G006082Y) := pow_two q11EdgeS005G006082Y
  have hBridge16 : (q11EdgeS005G006082Y ^ 2) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := hBridge15.trans hBridge14
  have hInt17 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((12791994637222668495707527034103823536169 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 1355700293595857982163186322480391187890625) * (1355700293595857982163186322480391187890625 : Int) = (1780530369178017576483559089534103823536169 : Int) * 1355700293595857982163186322480391187890625 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082P07U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (1780530369178017576483559089534103823536169) (1355700293595857982163186322480391187890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082P07LogArgument = N3.frac (1780530369178017576483559089534103823536169) (1355700293595857982163186322480391187890625) := by simp only [q11EdgeS005G006082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1780530369178017576483559089534103823536169 : Int) * 1355700293595857982163186322480391187890625 = (1780530369178017576483559089534103823536169 : Int) * 1355700293595857982163186322480391187890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082P07U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082P07AtanArgument_exact : q11EdgeS005G006082P07U / q11EdgeS005G006082Y = q11EdgeS005G006082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G006082P07U = N3.frac (113101700417025863987) (1164345435683009830625) := by simp only [q11EdgeS005G006082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1164345435683009830625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (113101700417025863987 : Int) * 1862952697092815729 * (1329563226981250000000 : Int) = (113101700417025863987 : Int) * 1164345435683009830625 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P07U / q11EdgeS005G006082Y) = N3.frac (113101700417025863987) (1329563226981250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082P07AtanArgument = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (113101700417025863987 : Int) * 1329563226981250000000 = (113101700417025863987 : Int) * 1329563226981250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P07U / q11EdgeS005G006082Y) = q11EdgeS005G006082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082P07LogK : Int := 0
def q11EdgeS005G006082P07LogDown : Rat := ((1444060943091 : Rat) / 1099511627776)
def q11EdgeS005G006082P07LogUp : Rat := ((361015235773 : Rat) / 274877906944)
def q11EdgeS005G006082P07LogY : Rat := ((344549315315 : Rat) / 2543572570867)
theorem q11EdgeS005G006082P07LogK_exact : logRed q11EdgeS005G006082P07LogArgument = q11EdgeS005G006082P07LogK := by
  have hBridge1 : q11EdgeS005G006082P07LogArgument = N3.frac (1780530369178017576483559089534103823536169) (1355700293595857982163186322480391187890625) := by simp only [q11EdgeS005G006082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1355700293595857982163186322480391187890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-335884943113510219370253293833155412328071 : Int) * 1780530369178017576483559089534103823536169 + (441139789220639431309815096487061483166624 : Int) * 1355700293595857982163186322480391187890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082P07LogArgument.num = (1780530369178017576483559089534103823536169 : Int) ∧ q11EdgeS005G006082P07LogArgument.den = (1355700293595857982163186322480391187890625 : Nat) := N3.canonical hInt2 (-335884943113510219370253293833155412328071) (441139789220639431309815096487061483166624) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1780530369178017576483559089534103823536169 := by decide +kernel
  have hInt6 : (1780530369178017576483559089534103823536169 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1780530369178017576483559089534103823536169 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 139 ≤ 1355700293595857982163186322480391187890625 := by decide +kernel
  have hInt9 : (1355700293595857982163186322480391187890625 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1355700293595857982163186322480391187890625 = 139 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2711400587191715964326372644960782375781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1780530369178017576483559089534103823536169 : Int) * 1 * (2711400587191715964326372644960782375781250 : Int) = (1780530369178017576483559089534103823536169 : Int) * 1355700293595857982163186322480391187890625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P07LogArgument / pow2z (1 : Int)) = N3.frac (1780530369178017576483559089534103823536169) (2711400587191715964326372644960782375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2711400587191715964326372644960782375781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1780530369178017576483559089534103823536169 : Int) * 3 ≤ (4 : Int) * 2711400587191715964326372644960782375781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2711400587191715964326372644960782375781250 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (1780530369178017576483559089534103823536169 : Int) * 3 < (2 : Int) * 2711400587191715964326372644960782375781250 := by decide +kernel
  have hBridge46 : (q11EdgeS005G006082P07LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 139 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1780530369178017576483559089534103823536169 : Int) - (Nat.log2 1355700293595857982163186322480391187890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G006082P07LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G006082P07LogDown_exact : rdn (q11EdgeS005G006082P07LogArgument / pow2z q11EdgeS005G006082P07LogK) = q11EdgeS005G006082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P07LogArgument = N3.frac (1780530369178017576483559089534103823536169) (1355700293595857982163186322480391187890625) := by simp only [q11EdgeS005G006082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1780530369178017576483559089534103823536169 : Int) * 1 * (1355700293595857982163186322480391187890625 : Int) = (1780530369178017576483559089534103823536169 : Int) * 1355700293595857982163186322480391187890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P07LogArgument / pow2z q11EdgeS005G006082P07LogK) = N3.frac (1780530369178017576483559089534103823536169) (1355700293595857982163186322480391187890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1355700293595857982163186322480391187890625 : Nat) := by decide +kernel
  have hInt17 : (1444060943091 : Int) * 1355700293595857982163186322480391187890625 ≤ (1780530369178017576483559089534103823536169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1780530369178017576483559089534103823536169 : Int) * 1099511627776 < ((1444060943091 : Int)+1) * 1355700293595857982163186322480391187890625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082P07LogArgument / pow2z q11EdgeS005G006082P07LogK)) = N3.frac (1444060943091) 1099511627776 := root129_rdn_cert (1444060943091 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P07LogDown = N3.frac (1444060943091) (1099511627776) := by simp only [q11EdgeS005G006082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1444060943091 : Int) * 1099511627776 = (1444060943091 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082P07LogArgument / pow2z q11EdgeS005G006082P07LogK)) = q11EdgeS005G006082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P07LogUp_exact : rup (q11EdgeS005G006082P07LogArgument / pow2z q11EdgeS005G006082P07LogK) = q11EdgeS005G006082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P07LogArgument = N3.frac (1780530369178017576483559089534103823536169) (1355700293595857982163186322480391187890625) := by simp only [q11EdgeS005G006082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1355700293595857982163186322480391187890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1780530369178017576483559089534103823536169 : Int) * 1 * (1355700293595857982163186322480391187890625 : Int) = (1780530369178017576483559089534103823536169 : Int) * 1355700293595857982163186322480391187890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P07LogArgument / pow2z q11EdgeS005G006082P07LogK) = N3.frac (1780530369178017576483559089534103823536169) (1355700293595857982163186322480391187890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1355700293595857982163186322480391187890625 : Nat) := by decide +kernel
  have hInt17 : ((1444060943092 : Int)-1) * 1355700293595857982163186322480391187890625 < (1780530369178017576483559089534103823536169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1780530369178017576483559089534103823536169 : Int) * 1099511627776 ≤ (1444060943092 : Int) * 1355700293595857982163186322480391187890625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082P07LogArgument / pow2z q11EdgeS005G006082P07LogK)) = N3.frac (1444060943092) 1099511627776 := root129_rup_cert (1444060943092 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P07LogUp = N3.frac (361015235773) (274877906944) := by simp only [q11EdgeS005G006082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1444060943092 : Int) * 274877906944 = (361015235773 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082P07LogArgument / pow2z q11EdgeS005G006082P07LogK)) = q11EdgeS005G006082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P07LogY_exact : logCoordinate q11EdgeS005G006082P07LogDown = q11EdgeS005G006082P07LogY := by
  have hBridge1 : q11EdgeS005G006082P07LogDown = N3.frac (1444060943091) (1099511627776) := by simp only [q11EdgeS005G006082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1444060943091 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (344549315315 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082P07LogDown - (1 : Rat)) = N3.frac (344549315315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1444060943091 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2543572570867 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P07LogDown + (1 : Rat)) = N3.frac (2543572570867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (344549315315 : Int) * 1099511627776 * (2543572570867 : Int) = (344549315315 : Int) * 1099511627776 * (2543572570867 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082P07LogDown - (1 : Rat)) / (q11EdgeS005G006082P07LogDown + (1 : Rat))) = N3.frac (344549315315) (2543572570867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082P07LogDown = ((q11EdgeS005G006082P07LogDown - (1 : Rat)) / (q11EdgeS005G006082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082P07LogDown = N3.frac (344549315315) (2543572570867) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (344549315315 : Int) * 2543572570867 = (344549315315 : Int) * 2543572570867 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082P07LogDown = q11EdgeS005G006082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082P07LogH0 : Rat := ((7904096418331420985151838076681454568496530443470305178693299036472710290901205471110289408476122703789924043726560006972631132 : Rat) / 7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157)
def q11EdgeS005G006082P07LogH1 : Rat := ((409244770299574268795685210539473102859675971604339422718742141693873765109169067670311629013096409511 : Rat) / 1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813)
def q11EdgeS005G006082P07LogH2 : Rat := ((190166717936364234881615634908023579523242024878982045572965221952063101981792 : Rat) / 938356868275904627810170887125851929284471341447926470257352205490788159939585)
def q11EdgeS005G006082P07LogH3 : Rat := ((4203951399600626935994121007890575497463910476227679 : Rat) / 29007464321677368366827695896330205942005847098955653)
def q11EdgeS005G006082P07LogH4 : Rat := ((72235803732092874750391604 : Rat) / 640506380903429013976037211)
def q11EdgeS005G006082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P07LogP1 : Rat := ((118714230684035293549225 : Rat) / 6469761423266959737131689)
def q11EdgeS005G006082P07LogP2 : Rat := ((14093068566902346800944708764474416897498100625 : Rat) / 41857812873993316546648911827316314490628927992721)
def q11EdgeS005G006082P07LogP3 : Rat := ((1673047792897171879837516853577599714941259366812119598493752440765625 : Rat) / 270810062994489070075085393109913976705475134617006196322468168972810435769)
def q11EdgeS005G006082P07LogP4 : Rat := ((198614581631410967028863298134453354440622814114106365008030862060214478315060625482625390625 : Rat) / 1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841)
def q11EdgeS005G006082P07LogP5 : Rat := ((23578377261004480413785606644805600406110216715508690607705675508967981831961264089594189743856191266106258291015625 : Rat) / 11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449)
def q11EdgeS005G006082P07LogP6 : Rat := ((2799088917318098130018211163252764787622807283842620228134379934140552461392258067680065115750650079032163155843487847199512024336181640625 : Rat) / 73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361)
theorem q11EdgeS005G006082P07LogH6_exact : hsum (q11EdgeS005G006082P07LogY ^ 2) 6 0 = q11EdgeS005G006082P07LogH6 := by
  have hBridge1 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge8 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082P07LogH5_exact : hsum (q11EdgeS005G006082P07LogY ^ 2) 5 1 = q11EdgeS005G006082P07LogH5 := by
  have hBridge1 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge8 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (118714230684035293549225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6469761423266959737131689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH6)) = q11EdgeS005G006082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 5 0 q11EdgeS005G006082P07LogH6 q11EdgeS005G006082P07LogH5 q11EdgeS005G006082P07LogH6_exact hBridge32
theorem q11EdgeS005G006082P07LogH4_exact : hsum (q11EdgeS005G006082P07LogY ^ 2) 4 2 = q11EdgeS005G006082P07LogH4 := by
  have hBridge1 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge8 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P07LogH4 = N3.frac (72235803732092874750391604) (640506380903429013976037211) := by simp only [q11EdgeS005G006082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71167375655936557108448579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (118714230684035293549225 : Int) * (1 : Int) * (71167375655936557108448579 : Int) = (118714230684035293549225 : Int) * 6469761423266959737131689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH5) = N3.frac (118714230684035293549225) (71167375655936557108448579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71167375655936557108448579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (640506380903429013976037211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71167375655936557108448579 + (118714230684035293549225 : Int) * 9) * (640506380903429013976037211 : Int) = (72235803732092874750391604 : Int) * 9 * 71167375655936557108448579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH5)) = N3.frac (72235803732092874750391604) (640506380903429013976037211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (640506380903429013976037211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (640506380903429013976037211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72235803732092874750391604 : Int) * 640506380903429013976037211 = (72235803732092874750391604 : Int) * 640506380903429013976037211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH5)) = q11EdgeS005G006082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 4 1 q11EdgeS005G006082P07LogH5 q11EdgeS005G006082P07LogH4 q11EdgeS005G006082P07LogH5_exact hBridge32
theorem q11EdgeS005G006082P07LogH3_exact : hsum (q11EdgeS005G006082P07LogY ^ 2) 3 3 = q11EdgeS005G006082P07LogH3 := by
  have hBridge1 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge8 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P07LogH3 = N3.frac (4203951399600626935994121007890575497463910476227679) (29007464321677368366827695896330205942005847098955653) := by simp only [q11EdgeS005G006082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P07LogH4 = N3.frac (72235803732092874750391604) (640506380903429013976037211) := by simp only [q11EdgeS005G006082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (640506380903429013976037211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4143923474525338338118242270904315134572263871279379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (118714230684035293549225 : Int) * (72235803732092874750391604 : Int) * (4143923474525338338118242270904315134572263871279379 : Int) = (8575417867898371125125533855180051841663800706900 : Int) * 6469761423266959737131689 * 640506380903429013976037211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH4) = N3.frac (8575417867898371125125533855180051841663800706900) (4143923474525338338118242270904315134572263871279379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4143923474525338338118242270904315134572263871279379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29007464321677368366827695896330205942005847098955653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4143923474525338338118242270904315134572263871279379 + (8575417867898371125125533855180051841663800706900 : Int) * 7) * (29007464321677368366827695896330205942005847098955653 : Int) = (4203951399600626935994121007890575497463910476227679 : Int) * 7 * 4143923474525338338118242270904315134572263871279379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH4)) = N3.frac (4203951399600626935994121007890575497463910476227679) (29007464321677368366827695896330205942005847098955653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29007464321677368366827695896330205942005847098955653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29007464321677368366827695896330205942005847098955653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4203951399600626935994121007890575497463910476227679 : Int) * 29007464321677368366827695896330205942005847098955653 = (4203951399600626935994121007890575497463910476227679 : Int) * 29007464321677368366827695896330205942005847098955653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH4)) = q11EdgeS005G006082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 3 2 q11EdgeS005G006082P07LogH4 q11EdgeS005G006082P07LogH3 q11EdgeS005G006082P07LogH4_exact hBridge32
theorem q11EdgeS005G006082P07LogH2_exact : hsum (q11EdgeS005G006082P07LogY ^ 2) 2 4 = q11EdgeS005G006082P07LogH2 := by
  have hBridge1 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge8 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P07LogH2 = N3.frac (190166717936364234881615634908023579523242024878982045572965221952063101981792) (938356868275904627810170887125851929284471341447926470257352205490788159939585) := by simp only [q11EdgeS005G006082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P07LogH3 = N3.frac (4203951399600626935994121007890575497463910476227679) (29007464321677368366827695896330205942005847098955653) := by simp only [q11EdgeS005G006082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29007464321677368366827695896330205942005847098955653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (187671373655180925562034177425170385856894268289585294051470441098157631987917 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (118714230684035293549225 : Int) * (4203951399600626935994121007890575497463910476227679 : Int) * (187671373655180925562034177425170385856894268289585294051470441098157631987917 : Int) = (499068856236661863916291496570638733269551317879350304298956170781093998775 : Int) * 6469761423266959737131689 * 29007464321677368366827695896330205942005847098955653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH3) = N3.frac (499068856236661863916291496570638733269551317879350304298956170781093998775) (187671373655180925562034177425170385856894268289585294051470441098157631987917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (187671373655180925562034177425170385856894268289585294051470441098157631987917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (938356868275904627810170887125851929284471341447926470257352205490788159939585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 187671373655180925562034177425170385856894268289585294051470441098157631987917 + (499068856236661863916291496570638733269551317879350304298956170781093998775 : Int) * 5) * (938356868275904627810170887125851929284471341447926470257352205490788159939585 : Int) = (190166717936364234881615634908023579523242024878982045572965221952063101981792 : Int) * 5 * 187671373655180925562034177425170385856894268289585294051470441098157631987917 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH3)) = N3.frac (190166717936364234881615634908023579523242024878982045572965221952063101981792) (938356868275904627810170887125851929284471341447926470257352205490788159939585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (938356868275904627810170887125851929284471341447926470257352205490788159939585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (938356868275904627810170887125851929284471341447926470257352205490788159939585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (190166717936364234881615634908023579523242024878982045572965221952063101981792 : Int) * 938356868275904627810170887125851929284471341447926470257352205490788159939585 = (190166717936364234881615634908023579523242024878982045572965221952063101981792 : Int) * 938356868275904627810170887125851929284471341447926470257352205490788159939585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH3)) = q11EdgeS005G006082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 2 3 q11EdgeS005G006082P07LogH3 q11EdgeS005G006082P07LogH2 q11EdgeS005G006082P07LogH3_exact hBridge32
theorem q11EdgeS005G006082P07LogH1_exact : hsum (q11EdgeS005G006082P07LogY ^ 2) 1 5 = q11EdgeS005G006082P07LogH1 := by
  have hBridge1 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge8 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P07LogH1 = N3.frac (409244770299574268795685210539473102859675971604339422718742141693873765109169067670311629013096409511) (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813) := by simp only [q11EdgeS005G006082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P07LogH2 = N3.frac (190166717936364234881615634908023579523242024878982045572965221952063101981792) (938356868275904627810170887125851929284471341447926470257352205490788159939585) := by simp only [q11EdgeS005G006082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (938356868275904627810170887125851929284471341447926470257352205490788159939585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (118714230684035293549225 : Int) * (190166717936364234881615634908023579523242024878982045572965221952063101981792 : Int) * (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 : Int) = (4515099124304683174080744334926711621098345687919621197135969868043960103956250249077165714201142240 : Int) * 6469761423266959737131689 * 938356868275904627810170887125851929284471341447926470257352205490788159939585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH2) = N3.frac (4515099124304683174080744334926711621098345687919621197135969868043960103956250249077165714201142240) (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 + (4515099124304683174080744334926711621098345687919621197135969868043960103956250249077165714201142240 : Int) * 3) * (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 : Int) = (409244770299574268795685210539473102859675971604339422718742141693873765109169067670311629013096409511 : Int) * 3 * 1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH2)) = N3.frac (409244770299574268795685210539473102859675971604339422718742141693873765109169067670311629013096409511) (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (409244770299574268795685210539473102859675971604339422718742141693873765109169067670311629013096409511 : Int) * 1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 = (409244770299574268795685210539473102859675971604339422718742141693873765109169067670311629013096409511 : Int) * 1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH2)) = q11EdgeS005G006082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 1 4 q11EdgeS005G006082P07LogH2 q11EdgeS005G006082P07LogH1 q11EdgeS005G006082P07LogH2_exact hBridge32
theorem q11EdgeS005G006082P07LogH0_exact : hsum (q11EdgeS005G006082P07LogY ^ 2) 0 6 = q11EdgeS005G006082P07LogH0 := by
  have hBridge1 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge8 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P07LogH0 = N3.frac (7904096418331420985151838076681454568496530443470305178693299036472710290901205471110289408476122703789924043726560006972631132) (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157) := by simp only [q11EdgeS005G006082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P07LogH1 = N3.frac (409244770299574268795685210539473102859675971604339422718742141693873765109169067670311629013096409511) (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813) := by simp only [q11EdgeS005G006082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (118714230684035293549225 : Int) * (409244770299574268795685210539473102859675971604339422718742141693873765109169067670311629013096409511 : Int) * (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 : Int) = (48583178067578695233247238790282401918142612757290725266239512514998076669853481801580397730817223915370649291822747236678975 : Int) * 6469761423266959737131689 * 1214189013525808756864813398613639173715732877749259404564818515477489415015638452263703389896685801813 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH1) = N3.frac (48583178067578695233247238790282401918142612757290725266239512514998076669853481801580397730817223915370649291822747236678975) (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 + (48583178067578695233247238790282401918142612757290725266239512514998076669853481801580397730817223915370649291822747236678975 : Int) * 1) * (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 : Int) = (7904096418331420985151838076681454568496530443470305178693299036472710290901205471110289408476122703789924043726560006972631132 : Int) * 1 * 7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH1)) = N3.frac (7904096418331420985151838076681454568496530443470305178693299036472710290901205471110289408476122703789924043726560006972631132) (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7904096418331420985151838076681454568496530443470305178693299036472710290901205471110289408476122703789924043726560006972631132 : Int) * 7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 = (7904096418331420985151838076681454568496530443470305178693299036472710290901205471110289408476122703789924043726560006972631132 : Int) * 7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P07LogY ^ 2) * q11EdgeS005G006082P07LogH1)) = q11EdgeS005G006082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 0 5 q11EdgeS005G006082P07LogH1 q11EdgeS005G006082P07LogH0 q11EdgeS005G006082P07LogH1_exact hBridge32
theorem q11EdgeS005G006082P07LogP0_exact : (q11EdgeS005G006082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P07LogP0 := by
  have hBridge1 : q11EdgeS005G006082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082P07LogP1_exact : (q11EdgeS005G006082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P07LogP1 := by
  have hBridge1 : q11EdgeS005G006082P07LogP1 = N3.frac (118714230684035293549225) (6469761423266959737131689) := by simp only [q11EdgeS005G006082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge10 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (118714230684035293549225 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 1 * 6469761423266959737131689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P07LogP0 * (q11EdgeS005G006082P07LogY ^ 2)) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (118714230684035293549225 : Int) * 6469761423266959737131689 = (118714230684035293549225 : Int) * 6469761423266959737131689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P07LogP0 * (q11EdgeS005G006082P07LogY ^ 2)) = q11EdgeS005G006082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 0 q11EdgeS005G006082P07LogP0 q11EdgeS005G006082P07LogP1 q11EdgeS005G006082P07LogP0_exact hBridge19
theorem q11EdgeS005G006082P07LogP2_exact : (q11EdgeS005G006082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P07LogP2 := by
  have hBridge1 : q11EdgeS005G006082P07LogP2 = N3.frac (14093068566902346800944708764474416897498100625) (41857812873993316546648911827316314490628927992721) := by simp only [q11EdgeS005G006082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P07LogP1 = N3.frac (118714230684035293549225) (6469761423266959737131689) := by simp only [q11EdgeS005G006082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge10 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge9.trans hBridge8
  have hInt11 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41857812873993316546648911827316314490628927992721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (118714230684035293549225 : Int) * (118714230684035293549225 : Int) * (41857812873993316546648911827316314490628927992721 : Int) = (14093068566902346800944708764474416897498100625 : Int) * 6469761423266959737131689 * 6469761423266959737131689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P07LogP1 * (q11EdgeS005G006082P07LogY ^ 2)) = N3.frac (14093068566902346800944708764474416897498100625) (41857812873993316546648911827316314490628927992721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41857812873993316546648911827316314490628927992721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41857812873993316546648911827316314490628927992721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14093068566902346800944708764474416897498100625 : Int) * 41857812873993316546648911827316314490628927992721 = (14093068566902346800944708764474416897498100625 : Int) * 41857812873993316546648911827316314490628927992721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P07LogP1 * (q11EdgeS005G006082P07LogY ^ 2)) = q11EdgeS005G006082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 1 q11EdgeS005G006082P07LogP1 q11EdgeS005G006082P07LogP2 q11EdgeS005G006082P07LogP1_exact hBridge19
theorem q11EdgeS005G006082P07LogP3_exact : (q11EdgeS005G006082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P07LogP3 := by
  have hBridge1 : q11EdgeS005G006082P07LogP3 = N3.frac (1673047792897171879837516853577599714941259366812119598493752440765625) (270810062994489070075085393109913976705475134617006196322468168972810435769) := by simp only [q11EdgeS005G006082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P07LogP2 = N3.frac (14093068566902346800944708764474416897498100625) (41857812873993316546648911827316314490628927992721) := by simp only [q11EdgeS005G006082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge10 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge9.trans hBridge8
  have hInt11 : (41857812873993316546648911827316314490628927992721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (270810062994489070075085393109913976705475134617006196322468168972810435769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14093068566902346800944708764474416897498100625 : Int) * (118714230684035293549225 : Int) * (270810062994489070075085393109913976705475134617006196322468168972810435769 : Int) = (1673047792897171879837516853577599714941259366812119598493752440765625 : Int) * 41857812873993316546648911827316314490628927992721 * 6469761423266959737131689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P07LogP2 * (q11EdgeS005G006082P07LogY ^ 2)) = N3.frac (1673047792897171879837516853577599714941259366812119598493752440765625) (270810062994489070075085393109913976705475134617006196322468168972810435769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (270810062994489070075085393109913976705475134617006196322468168972810435769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (270810062994489070075085393109913976705475134617006196322468168972810435769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1673047792897171879837516853577599714941259366812119598493752440765625 : Int) * 270810062994489070075085393109913976705475134617006196322468168972810435769 = (1673047792897171879837516853577599714941259366812119598493752440765625 : Int) * 270810062994489070075085393109913976705475134617006196322468168972810435769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P07LogP2 * (q11EdgeS005G006082P07LogY ^ 2)) = q11EdgeS005G006082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 2 q11EdgeS005G006082P07LogP2 q11EdgeS005G006082P07LogP3 q11EdgeS005G006082P07LogP2_exact hBridge19
theorem q11EdgeS005G006082P07LogP4_exact : (q11EdgeS005G006082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P07LogP4 := by
  have hBridge1 : q11EdgeS005G006082P07LogP4 = N3.frac (198614581631410967028863298134453354440622814114106365008030862060214478315060625482625390625) (1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841) := by simp only [q11EdgeS005G006082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P07LogP3 = N3.frac (1673047792897171879837516853577599714941259366812119598493752440765625) (270810062994489070075085393109913976705475134617006196322468168972810435769) := by simp only [q11EdgeS005G006082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge10 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge9.trans hBridge8
  have hInt11 : (270810062994489070075085393109913976705475134617006196322468168972810435769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1673047792897171879837516853577599714941259366812119598493752440765625 : Int) * (118714230684035293549225 : Int) * (1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841 : Int) = (198614581631410967028863298134453354440622814114106365008030862060214478315060625482625390625 : Int) * 270810062994489070075085393109913976705475134617006196322468168972810435769 * 6469761423266959737131689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P07LogP3 * (q11EdgeS005G006082P07LogY ^ 2)) = N3.frac (198614581631410967028863298134453354440622814114106365008030862060214478315060625482625390625) (1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (198614581631410967028863298134453354440622814114106365008030862060214478315060625482625390625 : Int) * 1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841 = (198614581631410967028863298134453354440622814114106365008030862060214478315060625482625390625 : Int) * 1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P07LogP3 * (q11EdgeS005G006082P07LogY ^ 2)) = q11EdgeS005G006082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 3 q11EdgeS005G006082P07LogP3 q11EdgeS005G006082P07LogP4 q11EdgeS005G006082P07LogP3_exact hBridge19
theorem q11EdgeS005G006082P07LogP5_exact : (q11EdgeS005G006082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P07LogP5 := by
  have hBridge1 : q11EdgeS005G006082P07LogP5 = N3.frac (23578377261004480413785606644805600406110216715508690607705675508967981831961264089594189743856191266106258291015625) (11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449) := by simp only [q11EdgeS005G006082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P07LogP4 = N3.frac (198614581631410967028863298134453354440622814114106365008030862060214478315060625482625390625) (1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841) := by simp only [q11EdgeS005G006082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge10 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge9.trans hBridge8
  have hInt11 : (1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (198614581631410967028863298134453354440622814114106365008030862060214478315060625482625390625 : Int) * (118714230684035293549225 : Int) * (11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449 : Int) = (23578377261004480413785606644805600406110216715508690607705675508967981831961264089594189743856191266106258291015625 : Int) * 1752076498594240630396556130755612083283885826478007798794831912665929891797458084074608066228983841 * 6469761423266959737131689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P07LogP4 * (q11EdgeS005G006082P07LogY ^ 2)) = N3.frac (23578377261004480413785606644805600406110216715508690607705675508967981831961264089594189743856191266106258291015625) (11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23578377261004480413785606644805600406110216715508690607705675508967981831961264089594189743856191266106258291015625 : Int) * 11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449 = (23578377261004480413785606644805600406110216715508690607705675508967981831961264089594189743856191266106258291015625 : Int) * 11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P07LogP4 * (q11EdgeS005G006082P07LogY ^ 2)) = q11EdgeS005G006082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 4 q11EdgeS005G006082P07LogP4 q11EdgeS005G006082P07LogP5 q11EdgeS005G006082P07LogP4_exact hBridge19
theorem q11EdgeS005G006082P07LogP6_exact : (q11EdgeS005G006082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P07LogP6 := by
  have hBridge1 : q11EdgeS005G006082P07LogP6 = N3.frac (2799088917318098130018211163252764787622807283842620228134379934140552461392258067680065115750650079032163155843487847199512024336181640625) (73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361) := by simp only [q11EdgeS005G006082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P07LogP5 = N3.frac (23578377261004480413785606644805600406110216715508690607705675508967981831961264089594189743856191266106258291015625) (11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449) := by simp only [q11EdgeS005G006082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge10 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge9.trans hBridge8
  have hInt11 : (11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23578377261004480413785606644805600406110216715508690607705675508967981831961264089594189743856191266106258291015625 : Int) * (118714230684035293549225 : Int) * (73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361 : Int) = (2799088917318098130018211163252764787622807283842620228134379934140552461392258067680065115750650079032163155843487847199512024336181640625 : Int) * 11335516941217665642018168597245558681931295571014450870746117639188617913753754674327141429646905454364434912604238470037449 * 6469761423266959737131689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P07LogP5 * (q11EdgeS005G006082P07LogY ^ 2)) = N3.frac (2799088917318098130018211163252764787622807283842620228134379934140552461392258067680065115750650079032163155843487847199512024336181640625) (73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2799088917318098130018211163252764787622807283842620228134379934140552461392258067680065115750650079032163155843487847199512024336181640625 : Int) * 73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361 = (2799088917318098130018211163252764787622807283842620228134379934140552461392258067680065115750650079032163155843487847199512024336181640625 : Int) * 73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P07LogP5 * (q11EdgeS005G006082P07LogY ^ 2)) = q11EdgeS005G006082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07LogY ^ 2) 5 q11EdgeS005G006082P07LogP5 q11EdgeS005G006082P07LogP6 q11EdgeS005G006082P07LogP5_exact hBridge19
def q11EdgeS005G006082P07LogPositive : QI := ⟨((74929831071 : Rat) / 274877906944), ((299719324309 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082P07LogPositive_exact : logPos q11EdgeS005G006082P07LogArgument q11EdgeS005G006082P07LogK = q11EdgeS005G006082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082P07LogArgument q11EdgeS005G006082P07LogK q11EdgeS005G006082P07LogDown q11EdgeS005G006082P07LogUp q11EdgeS005G006082P07LogY q11EdgeS005G006082P07LogH0 q11EdgeS005G006082P07LogP6 q11EdgeS005G006082P07LogPositive
    q11EdgeS005G006082P07LogDown_exact q11EdgeS005G006082P07LogUp_exact q11EdgeS005G006082P07LogY_exact q11EdgeS005G006082P07LogH0_exact q11EdgeS005G006082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P07LogDown = N3.frac (1444060943091) (1099511627776) := by simp only [q11EdgeS005G006082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P07LogUp = N3.frac (361015235773) (274877906944) := by simp only [q11EdgeS005G006082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P07LogY = N3.frac (344549315315) (2543572570867) := by simp only [q11EdgeS005G006082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082P07LogH0 = N3.frac (7904096418331420985151838076681454568496530443470305178693299036472710290901205471110289408476122703789924043726560006972631132) (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157) := by simp only [q11EdgeS005G006082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P07LogP6 = N3.frac (2799088917318098130018211163252764787622807283842620228134379934140552461392258067680065115750650079032163155843487847199512024336181640625) (73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361) := by simp only [q11EdgeS005G006082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1444060943091 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2543572570867 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2543572570867 ≤ (344549315315 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G006082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (344549315315 : Int) * (7904096418331420985151838076681454568496530443470305178693299036472710290901205471110289408476122703789924043726560006972631132 : Int) * (19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 : Int) = (2723351009119834915185088590634341638933758333250746961852874909395221543412364819379182228541944435116744884861842371482681682474653386580 : Int) * 2543572570867 * 7855513240263842289918590837891172166578387830713014453427059523957712214231351989308709010745305479874553394434737259735952157 := by decide +kernel
  have hBridge21 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0) = N3.frac (2723351009119834915185088590634341638933758333250746961852874909395221543412364819379182228541944435116744884861842371482681682474653386580) (19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2723351009119834915185088590634341638933758333250746961852874909395221543412364819379182228541944435116744884861842371482681682474653386580 : Int) * (19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 : Int) = (5446702018239669830370177181268683277867516666501493923705749818790443086824729638758364457083888870233489769723684742965363364949306773160 : Int) * 1 * 19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) = N3.frac (5446702018239669830370177181268683277867516666501493923705749818790443086824729638758364457083888870233489769723684742965363364949306773160) (19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (186540754681019111414448420984094695017640564779298419314639665370195318377958074296016842674362739657169425910553090559960648004348793247057909114696117564489987 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (344549315315 : Int) * (2799088917318098130018211163252764787622807283842620228134379934140552461392258067680065115750650079032163155843487847199512024336181640625 : Int) * (186540754681019111414448420984094695017640564779298419314639665370195318377958074296016842674362739657169425910553090559960648004348793247057909114696117564489987 : Int) = (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875 : Int) * 2543572570867 * 73338090219079138439720950425588459227115887096309166914054124139147479778537322930803969038459829947303116791451044898543072461782346325071674621361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) = N3.frac (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875) (186540754681019111414448420984094695017640564779298419314639665370195318377958074296016842674362739657169425910553090559960648004348793247057909114696117564489987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2543572570867 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (344549315315 : Int) * (344549315315 : Int) * (6469761423266959737131689 : Int) = (118714230684035293549225 : Int) * 2543572570867 * 2543572570867 := by decide +kernel
  have hBridge36 : (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) = N3.frac (118714230684035293549225) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G006082P07LogY ^ 2) = (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogY) := pow_two q11EdgeS005G006082P07LogY
  have hBridge38 : (q11EdgeS005G006082P07LogY ^ 2) = N3.frac (118714230684035293549225) (6469761423266959737131689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6469761423266959737131689 - (118714230684035293549225 : Int) * 1) * (6469761423266959737131689 : Int) = (6351047192582924443582464 : Int) * 1 * 6469761423266959737131689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2)) = N3.frac (6351047192582924443582464) (6469761423266959737131689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (186540754681019111414448420984094695017640564779298419314639665370195318377958074296016842674362739657169425910553090559960648004348793247057909114696117564489987 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6469761423266959737131689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (183117901698598900866052745859889892449923965589235767401291435004689485370328350159141364015442922805119414686516504961914495553607257110859074708756086298509312 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6351047192582924443582464 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875 : Int) * 6469761423266959737131689 * (183117901698598900866052745859889892449923965589235767401291435004689485370328350159141364015442922805119414686516504961914495553607257110859074708756086298509312 : Int) = (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875 : Int) * 186540754681019111414448420984094695017640564779298419314639665370195318377958074296016842674362739657169425910553090559960648004348793247057909114696117564489987 * (6351047192582924443582464 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))) = N3.frac (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875) (183117901698598900866052745859889892449923965589235767401291435004689485370328350159141364015442922805119414686516504961914495553607257110859074708756086298509312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (183117901698598900866052745859889892449923965589235767401291435004689485370328350159141364015442922805119414686516504961914495553607257110859074708756086298509312 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (91558950849299450433026372929944946224961982794617883700645717502344742685164175079570682007721461402559707343258252480957247776803628555429537354378043149254656 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875 : Int) * (91558950849299450433026372929944946224961982794617883700645717502344742685164175079570682007721461402559707343258252480957247776803628555429537354378043149254656 : Int) = (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875 : Int) * 1 * 183117901698598900866052745859889892449923965589235767401291435004689485370328350159141364015442922805119414686516504961914495553607257110859074708756086298509312 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2)))) = N3.frac (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875) (91558950849299450433026372929944946224961982794617883700645717502344742685164175079570682007721461402559707343258252480957247776803628555429537354378043149254656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G006082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G006082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G006082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G006082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((361015235773 : Int) * 1099511627776 - (1444060943091 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G006082P07LogUp - q11EdgeS005G006082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1444060943091 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1444060943091 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1444060943091 : Int) = (1 : Int) * 1099511627776 * (1444060943091 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G006082P07LogUp - q11EdgeS005G006082P07LogDown) / q11EdgeS005G006082P07LogDown) = N3.frac (1) (1444060943091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (91558950849299450433026372929944946224961982794617883700645717502344742685164175079570682007721461402559707343258252480957247776803628555429537354378043149254656 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((5446702018239669830370177181268683277867516666501493923705749818790443086824729638758364457083888870233489769723684742965363364949306773160 : Int) * 91558950849299450433026372929944946224961982794617883700645717502344742685164175079570682007721461402559707343258252480957247776803628555429537354378043149254656 - (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875 : Int) * 19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119) * (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) = (1921792308913339539052564689105547693282894193919203732758834377854623858673584834999981702196502692297734452975144404079414333710276735744959962189062934222369305 : Int) * 19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 * 91558950849299450433026372929944946224961982794617883700645717502344742685164175079570682007721461402559707343258252480957247776803628555429537354378043149254656 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))))) = N3.frac (1921792308913339539052564689105547693282894193919203732758834377854623858673584834999981702196502692297734452975144404079414333710276735744959962189062934222369305) (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G006082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1921792308913339539052564689105547693282894193919203732758834377854623858673584834999981702196502692297734452975144404079414333710276735744959962189062934222369305 : Int) * 1 + (0 : Int) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512) * (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) = (1921792308913339539052564689105547693282894193919203732758834377854623858673584834999981702196502692297734452975144404079414333710276735744959962189062934222369305 : Int) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))))) + ((q11EdgeS005G006082P07LogK : Rat) * L2.lo)) = N3.frac (1921792308913339539052564689105547693282894193919203732758834377854623858673584834999981702196502692297734452975144404079414333710276735744959962189062934222369305) (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (91558950849299450433026372929944946224961982794617883700645717502344742685164175079570682007721461402559707343258252480957247776803628555429537354378043149254656 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((5446702018239669830370177181268683277867516666501493923705749818790443086824729638758364457083888870233489769723684742965363364949306773160 : Int) * 91558950849299450433026372929944946224961982794617883700645717502344742685164175079570682007721461402559707343258252480957247776803628555429537354378043149254656 + (964424169967755356755756504779829795856179636126169661819269706120202143548540488860951366106502706996682453209243379054115208187141001658817138671875 : Int) * 19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119) * (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) = (1921792309061860861227599014045934195018987982481055396722264505774791393416095965106456937481089202678135869852633501873637814084610477805779676444520773577838055 : Int) * 19981068008017658790751666453672720424507904309446889354978794632017355235344167043759147676574244987195780906135826141996250553568604010119 * 91558950849299450433026372929944946224961982794617883700645717502344742685164175079570682007721461402559707343258252480957247776803628555429537354378043149254656 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))))) = N3.frac (1921792309061860861227599014045934195018987982481055396722264505774791393416095965106456937481089202678135869852633501873637814084610477805779676444520773577838055) (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1444060943091 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1921792309061860861227599014045934195018987982481055396722264505774791393416095965106456937481089202678135869852633501873637814084610477805779676444520773577838055 : Int) * 1444060943091 + (1 : Int) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512) * (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) = (1921792309066742953807643114898372399587224050509392473964721926781216393677387479146789315408615974741238206850231244394016672410729773708055889084710529770163687 : Int) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 * 1444060943091 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))))) + ((q11EdgeS005G006082P07LogUp - q11EdgeS005G006082P07LogDown) / q11EdgeS005G006082P07LogDown)) = N3.frac (1921792309066742953807643114898372399587224050509392473964721926781216393677387479146789315408615974741238206850231244394016672410729773708055889084710529770163687) (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G006082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1921792309066742953807643114898372399587224050509392473964721926781216393677387479146789315408615974741238206850231244394016672410729773708055889084710529770163687 : Int) * 1 + (0 : Int) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512) * (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Int) = (1921792309066742953807643114898372399587224050509392473964721926781216393677387479146789315408615974741238206850231244394016672410729773708055889084710529770163687 : Int) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))))) + ((q11EdgeS005G006082P07LogUp - q11EdgeS005G006082P07LogDown) / q11EdgeS005G006082P07LogDown)) + ((q11EdgeS005G006082P07LogK : Rat) * L2.hi)) = N3.frac (1921792309066742953807643114898372399587224050509392473964721926781216393677387479146789315408615974741238206850231244394016672410729773708055889084710529770163687) (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Nat) := by decide +kernel
  have hInt113 : (299719324284 : Int) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 ≤ (1921792308913339539052564689105547693282894193919203732758834377854623858673584834999981702196502692297734452975144404079414333710276735744959962189062934222369305 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1921792308913339539052564689105547693282894193919203732758834377854623858673584834999981702196502692297734452975144404079414333710276735744959962189062934222369305 : Int) * 1099511627776 < ((299719324284 : Int)+1) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))))) + ((q11EdgeS005G006082P07LogK : Rat) * L2.lo))) = N3.frac (299719324284) 1099511627776 := root129_rdn_cert (299719324284 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 : Nat) := by decide +kernel
  have hInt117 : ((299719324309 : Int)-1) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 < (1921792309066742953807643114898372399587224050509392473964721926781216393677387479146789315408615974741238206850231244394016672410729773708055889084710529770163687 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1921792309066742953807643114898372399587224050509392473964721926781216393677387479146789315408615974741238206850231244394016672410729773708055889084710529770163687 : Int) * 1099511627776 ≤ (299719324309 : Int) * 7050039215396057683343030715605760859322072675185577044949720247680545186757641481126942514594552527997097465430885441033708078813879398768074376287109322492608512 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))))) + ((q11EdgeS005G006082P07LogUp - q11EdgeS005G006082P07LogDown) / q11EdgeS005G006082P07LogDown)) + ((q11EdgeS005G006082P07LogK : Rat) * L2.hi))) = N3.frac (299719324309) 1099511627776 := root129_rup_cert (299719324309 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G006082P07LogPositive.lo = N3.frac (74929831071) (274877906944) := by simp only [q11EdgeS005G006082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G006082P07LogPositive.hi = N3.frac (299719324309) (1099511627776) := by simp only [q11EdgeS005G006082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (299719324284 : Int) * 274877906944 = (74929831071 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))))) + ((q11EdgeS005G006082P07LogK : Rat) * L2.lo))) = q11EdgeS005G006082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (299719324309 : Int) * 1099511627776 = (299719324309 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P07LogY * q11EdgeS005G006082P07LogP6) / ((1 : Rat) - (q11EdgeS005G006082P07LogY ^ 2))))) + ((q11EdgeS005G006082P07LogUp - q11EdgeS005G006082P07LogDown) / q11EdgeS005G006082P07LogDown)) + ((q11EdgeS005G006082P07LogK : Rat) * L2.hi))) = q11EdgeS005G006082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G006082P07LogValue : QI := ⟨((74929831071 : Rat) / 274877906944), ((299719324309 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G006082P07LogValue_exact : logI q11EdgeS005G006082P07LogArgument = q11EdgeS005G006082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082P07LogArgument q11EdgeS005G006082P07LogK q11EdgeS005G006082P07LogPositive q11EdgeS005G006082P07LogValue q11EdgeS005G006082P07LogK_exact q11EdgeS005G006082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P07LogArgument = N3.frac (1780530369178017576483559089534103823536169) (1355700293595857982163186322480391187890625) := by simp only [q11EdgeS005G006082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1355700293595857982163186322480391187890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1355700293595857982163186322480391187890625 < (1780530369178017576483559089534103823536169 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P07LogPositive.lo = N3.frac (74929831071) (274877906944) := by simp only [q11EdgeS005G006082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082P07LogPositive.hi = N3.frac (299719324309) (1099511627776) := by simp only [q11EdgeS005G006082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082P07LogValue.lo = N3.frac (74929831071) (274877906944) := by simp only [q11EdgeS005G006082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082P07LogValue.hi = N3.frac (299719324309) (1099511627776) := by simp only [q11EdgeS005G006082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (74929831071 : Int) * 274877906944 = (74929831071 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P07LogPositive.lo = q11EdgeS005G006082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (299719324309 : Int) * 1099511627776 = (299719324309 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082P07LogPositive.hi = q11EdgeS005G006082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082P07AtanMagnitude : Rat := ((113101700417025863987 : Rat) / 1329563226981250000000)
def q11EdgeS005G006082P07AtanReduced : Rat := ((113101700417025863987 : Rat) / 1329563226981250000000)
def q11EdgeS005G006082P07AtanRatio : Rat := ((113101700417025863987 : Rat) / 1329563226981250000000)
def q11EdgeS005G006082P07AtanDown : Rat := ((46765972541 : Rat) / 549755813888)
def q11EdgeS005G006082P07AtanUp : Rat := ((93531945083 : Rat) / 1099511627776)
def q11EdgeS005G006082P07AtanIndex : Nat := 0
theorem q11EdgeS005G006082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082P07AtanArgument = q11EdgeS005G006082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082P07AtanArgument = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1329563226981250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1329563226981250000000 ≤ (113101700417025863987 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P07AtanMagnitude = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (113101700417025863987 : Int) * 1329563226981250000000 = (113101700417025863987 : Int) * 1329563226981250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P07AtanArgument = q11EdgeS005G006082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082P07AtanMagnitude = q11EdgeS005G006082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G006082P07AtanMagnitude = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1329563226981250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (113101700417025863987 : Int) * 1 ≤ (1 : Int) * 1329563226981250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P07AtanReduced = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (113101700417025863987 : Int) * 1329563226981250000000 = (113101700417025863987 : Int) * 1329563226981250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P07AtanMagnitude = q11EdgeS005G006082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P07AtanIndex_exact : atIdx q11EdgeS005G006082P07AtanReduced = q11EdgeS005G006082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G006082P07AtanReduced = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1329563226981250000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (113101700417025863987 : Int) * 8 < (1 : Int) * 1329563226981250000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G006082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G006082P07AtanIndex]
theorem q11EdgeS005G006082P07AtanRatio_exact : (q11EdgeS005G006082P07AtanReduced - (q11EdgeS005G006082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082P07AtanReduced * ((q11EdgeS005G006082P07AtanIndex : Rat) / 4)) = q11EdgeS005G006082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G006082P07AtanReduced = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G006082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G006082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G006082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((113101700417025863987 : Int) * 1 - (0 : Int) * 1329563226981250000000) * (1329563226981250000000 : Int) = (113101700417025863987 : Int) * 1329563226981250000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082P07AtanReduced - ((q11EdgeS005G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (113101700417025863987) (1329563226981250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (113101700417025863987 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1329563226981250000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P07AtanReduced * ((q11EdgeS005G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082P07AtanReduced * ((q11EdgeS005G006082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (113101700417025863987 : Int) * 1 * (1329563226981250000000 : Int) = (113101700417025863987 : Int) * 1329563226981250000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082P07AtanReduced - ((q11EdgeS005G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P07AtanReduced * ((q11EdgeS005G006082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (113101700417025863987) (1329563226981250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082P07AtanRatio = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1329563226981250000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (113101700417025863987 : Int) * 1329563226981250000000 = (113101700417025863987 : Int) * 1329563226981250000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082P07AtanReduced - ((q11EdgeS005G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P07AtanReduced * ((q11EdgeS005G006082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082P07AtanDown_exact : rdn q11EdgeS005G006082P07AtanRatio = q11EdgeS005G006082P07AtanDown := by
  have hBridge1 : q11EdgeS005G006082P07AtanRatio = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1329563226981250000000 : Nat) := by decide +kernel
  have hInt3 : (93531945082 : Int) * 1329563226981250000000 ≤ (113101700417025863987 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (113101700417025863987 : Int) * 1099511627776 < ((93531945082 : Int)+1) * 1329563226981250000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082P07AtanRatio) = N3.frac (93531945082) 1099511627776 := root129_rdn_cert (93531945082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (93531945082 : Int) * 549755813888 = (46765972541 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082P07AtanRatio) = q11EdgeS005G006082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082P07AtanUp_exact : rup q11EdgeS005G006082P07AtanRatio = q11EdgeS005G006082P07AtanUp := by
  have hBridge1 : q11EdgeS005G006082P07AtanRatio = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1329563226981250000000 : Nat) := by decide +kernel
  have hInt3 : ((93531945083 : Int)-1) * 1329563226981250000000 < (113101700417025863987 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (113101700417025863987 : Int) * 1099511627776 ≤ (93531945083 : Int) * 1329563226981250000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082P07AtanRatio) = N3.frac (93531945083) 1099511627776 := root129_rup_cert (93531945083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P07AtanUp = N3.frac (93531945083) (1099511627776) := by simp only [q11EdgeS005G006082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (93531945083 : Int) * 1099511627776 = (93531945083 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082P07AtanRatio) = q11EdgeS005G006082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082P07AtanH0 : Rat := ((8716803333597651550989397982071375077643111196879781249042057752082002856036091428183675883083995214256820312541352370317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G006082P07AtanH1 : Rat := ((9595345850169513439815527013485206242359248024567170559319689382177672941004544057791362978731803 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G006082P07AtanH2 : Rat := ((19033305950612435046214500387327270771221271470564937138077068725085755517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G006082P07AtanH3 : Rat := ((8992445941150752167603332385589456381417223216879 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G006082P07AtanH4 : Rat := ((3304862498250880136471855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G006082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P07AtanP1 : Rat := ((2187056187705565996681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G006082P07AtanP2 : Rat := ((4783214768181203926253828406366452903015761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G006082P07AtanP3 : Rat := ((10461159455875346479273176662417893872914627281802268240616689241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G006082P07AtanP4 : Rat := ((22879143518546768416186624762629648374555197685236535414782786145142610737408614409121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G006082P07AtanP5 : Rat := ((50037972401641404813348240500034986581151581368378252992178203928998597058201766562387553678353676262127401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G006082P07AtanP6 : Rat := ((109435857161250175221865338598652533199914418739046260559713675398495875362788537946220264754223889121337765426388317299965156081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G006082P07AtanH6_exact : hsum (-q11EdgeS005G006082P07AtanDown ^ 2) 6 0 = q11EdgeS005G006082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge8 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (-2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082P07AtanH5_exact : hsum (-q11EdgeS005G006082P07AtanDown ^ 2) 5 1 = q11EdgeS005G006082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge8 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (-2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2187056187705565996681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH6)) = q11EdgeS005G006082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P07AtanDown ^ 2) 5 0 q11EdgeS005G006082P07AtanH6 q11EdgeS005G006082P07AtanH5 q11EdgeS005G006082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_715253810e26cf23 : q11EdgeS005G006082P07AtanH4 = N3.frac (3304862498250880136471855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanH4_exact : hsum (-q11EdgeS005G006082P07AtanDown ^ 2) 4 2 = q11EdgeS005G006082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge8 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (-2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P07AtanH4 = N3.frac (3304862498250880136471855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_715253810e26cf23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2187056187705565996681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2187056187705565996681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH5) = N3.frac (-2187056187705565996681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2187056187705565996681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304862498250880136471855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH5)) = N3.frac (3304862498250880136471855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304862498250880136471855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304862498250880136471855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH5)) = q11EdgeS005G006082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P07AtanDown ^ 2) 4 1 q11EdgeS005G006082P07AtanH5 q11EdgeS005G006082P07AtanH4 q11EdgeS005G006082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_905a3bd2af13030b : q11EdgeS005G006082P07AtanH3 = N3.frac (8992445941150752167603332385589456381417223216879) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanH3_exact : hsum (-q11EdgeS005G006082P07AtanDown ^ 2) 3 3 = q11EdgeS005G006082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge8 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (-2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P07AtanH3 = N3.frac (8992445941150752167603332385589456381417223216879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_905a3bd2af13030b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P07AtanH4 = N3.frac (3304862498250880136471855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_715253810e26cf23
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2187056187705565996681 : Int) * (3304862498250880136471855 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7227919976315662683138216691792114671979913255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH4) = N3.frac (-7227919976315662683138216691792114671979913255) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7227919976315662683138216691792114671979913255 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8992445941150752167603332385589456381417223216879 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH4)) = N3.frac (8992445941150752167603332385589456381417223216879) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8992445941150752167603332385589456381417223216879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8992445941150752167603332385589456381417223216879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH4)) = q11EdgeS005G006082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P07AtanDown ^ 2) 3 2 q11EdgeS005G006082P07AtanH4 q11EdgeS005G006082P07AtanH3 q11EdgeS005G006082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c07d8e89510838e8 : q11EdgeS005G006082P07AtanH2 = N3.frac (19033305950612435046214500387327270771221271470564937138077068725085755517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanH2_exact : hsum (-q11EdgeS005G006082P07AtanDown ^ 2) 2 4 = q11EdgeS005G006082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge8 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (-2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P07AtanH2 = N3.frac (19033305950612435046214500387327270771221271470564937138077068725085755517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c07d8e89510838e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P07AtanH3 = N3.frac (8992445941150752167603332385589456381417223216879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_905a3bd2af13030b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2187056187705565996681 : Int) * (8992445941150752167603332385589456381417223216879 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-19666984538201554510928572580928756594640520058274878566689684657178599 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH3) = N3.frac (-19666984538201554510928572580928756594640520058274878566689684657178599) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-19666984538201554510928572580928756594640520058274878566689684657178599 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19033305950612435046214500387327270771221271470564937138077068725085755517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH3)) = N3.frac (19033305950612435046214500387327270771221271470564937138077068725085755517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19033305950612435046214500387327270771221271470564937138077068725085755517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19033305950612435046214500387327270771221271470564937138077068725085755517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH3)) = q11EdgeS005G006082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P07AtanDown ^ 2) 2 3 q11EdgeS005G006082P07AtanH3 q11EdgeS005G006082P07AtanH2 q11EdgeS005G006082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_52f71be4548d0c01 : q11EdgeS005G006082P07AtanH1 = N3.frac (9595345850169513439815527013485206242359248024567170559319689382177672941004544057791362978731803) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanH1_exact : hsum (-q11EdgeS005G006082P07AtanDown ^ 2) 1 5 = q11EdgeS005G006082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge8 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (-2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P07AtanH1 = N3.frac (9595345850169513439815527013485206242359248024567170559319689382177672941004544057791362978731803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_52f71be4548d0c01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P07AtanH2 = N3.frac (19033305950612435046214500387327270771221271470564937138077068725085755517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c07d8e89510838e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2187056187705565996681 : Int) * (19033305950612435046214500387327270771221271470564937138077068725085755517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-41626909551780095990137324896952712195922769659133930089814746863982462419830298757547999439077 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH2) = N3.frac (-41626909551780095990137324896952712195922769659133930089814746863982462419830298757547999439077) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-41626909551780095990137324896952712195922769659133930089814746863982462419830298757547999439077 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9595345850169513439815527013485206242359248024567170559319689382177672941004544057791362978731803 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH2)) = N3.frac (9595345850169513439815527013485206242359248024567170559319689382177672941004544057791362978731803) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9595345850169513439815527013485206242359248024567170559319689382177672941004544057791362978731803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9595345850169513439815527013485206242359248024567170559319689382177672941004544057791362978731803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH2)) = q11EdgeS005G006082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P07AtanDown ^ 2) 1 4 q11EdgeS005G006082P07AtanH2 q11EdgeS005G006082P07AtanH1 q11EdgeS005G006082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7d6dc7b010c4b8ff : q11EdgeS005G006082P07AtanH0 = N3.frac (8716803333597651550989397982071375077643111196879781249042057752082002856036091428183675883083995214256820312541352370317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanH0_exact : hsum (-q11EdgeS005G006082P07AtanDown ^ 2) 0 6 = q11EdgeS005G006082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge8 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (-2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P07AtanH0 = N3.frac (8716803333597651550989397982071375077643111196879781249042057752082002856036091428183675883083995214256820312541352370317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7d6dc7b010c4b8ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P07AtanH1 = N3.frac (9595345850169513439815527013485206242359248024567170559319689382177672941004544057791362978731803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_52f71be4548d0c01
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2187056187705565996681 : Int) * (9595345850169513439815527013485206242359248024567170559319689382177672941004544057791362978731803 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-20985560514788159125601950536472719771371783738636204042155793243528404011129997003551801599283678248457510589087145843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH1) = N3.frac (-20985560514788159125601950536472719771371783738636204042155793243528404011129997003551801599283678248457510589087145843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-20985560514788159125601950536472719771371783738636204042155793243528404011129997003551801599283678248457510589087145843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8716803333597651550989397982071375077643111196879781249042057752082002856036091428183675883083995214256820312541352370317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH1)) = N3.frac (8716803333597651550989397982071375077643111196879781249042057752082002856036091428183675883083995214256820312541352370317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8716803333597651550989397982071375077643111196879781249042057752082002856036091428183675883083995214256820312541352370317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8716803333597651550989397982071375077643111196879781249042057752082002856036091428183675883083995214256820312541352370317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P07AtanDown ^ 2)) * q11EdgeS005G006082P07AtanH1)) = q11EdgeS005G006082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P07AtanDown ^ 2) 0 5 q11EdgeS005G006082P07AtanH1 q11EdgeS005G006082P07AtanH0 q11EdgeS005G006082P07AtanH1_exact hBridge33
theorem q11EdgeS005G006082P07AtanP0_exact : (q11EdgeS005G006082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G006082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9071649a3d687b14 : q11EdgeS005G006082P07AtanP1 = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanP1_exact : (q11EdgeS005G006082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G006082P07AtanP1 = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9071649a3d687b14
  have hBridge2 : q11EdgeS005G006082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge10 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2187056187705565996681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P07AtanP0 * (q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2187056187705565996681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2187056187705565996681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P07AtanP0 * (q11EdgeS005G006082P07AtanDown ^ 2)) = q11EdgeS005G006082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07AtanDown ^ 2) 0 q11EdgeS005G006082P07AtanP0 q11EdgeS005G006082P07AtanP1 q11EdgeS005G006082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a17891631e807800 : q11EdgeS005G006082P07AtanP2 = N3.frac (4783214768181203926253828406366452903015761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanP2_exact : (q11EdgeS005G006082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G006082P07AtanP2 = N3.frac (4783214768181203926253828406366452903015761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a17891631e807800
  have hBridge2 : q11EdgeS005G006082P07AtanP1 = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9071649a3d687b14
  have hBridge3 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge10 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2187056187705565996681 : Int) * (2187056187705565996681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4783214768181203926253828406366452903015761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P07AtanP1 * (q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (4783214768181203926253828406366452903015761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4783214768181203926253828406366452903015761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4783214768181203926253828406366452903015761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P07AtanP1 * (q11EdgeS005G006082P07AtanDown ^ 2)) = q11EdgeS005G006082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07AtanDown ^ 2) 1 q11EdgeS005G006082P07AtanP1 q11EdgeS005G006082P07AtanP2 q11EdgeS005G006082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c4d29589523a16e1 : q11EdgeS005G006082P07AtanP3 = N3.frac (10461159455875346479273176662417893872914627281802268240616689241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanP3_exact : (q11EdgeS005G006082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G006082P07AtanP3 = N3.frac (10461159455875346479273176662417893872914627281802268240616689241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c4d29589523a16e1
  have hBridge2 : q11EdgeS005G006082P07AtanP2 = N3.frac (4783214768181203926253828406366452903015761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a17891631e807800
  have hBridge3 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge10 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4783214768181203926253828406366452903015761 : Int) * (2187056187705565996681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10461159455875346479273176662417893872914627281802268240616689241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P07AtanP2 * (q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (10461159455875346479273176662417893872914627281802268240616689241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10461159455875346479273176662417893872914627281802268240616689241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10461159455875346479273176662417893872914627281802268240616689241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P07AtanP2 * (q11EdgeS005G006082P07AtanDown ^ 2)) = q11EdgeS005G006082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07AtanDown ^ 2) 2 q11EdgeS005G006082P07AtanP2 q11EdgeS005G006082P07AtanP3 q11EdgeS005G006082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_45e6e07c249bb110 : q11EdgeS005G006082P07AtanP4 = N3.frac (22879143518546768416186624762629648374555197685236535414782786145142610737408614409121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanP4_exact : (q11EdgeS005G006082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G006082P07AtanP4 = N3.frac (22879143518546768416186624762629648374555197685236535414782786145142610737408614409121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_45e6e07c249bb110
  have hBridge2 : q11EdgeS005G006082P07AtanP3 = N3.frac (10461159455875346479273176662417893872914627281802268240616689241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c4d29589523a16e1
  have hBridge3 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge10 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10461159455875346479273176662417893872914627281802268240616689241 : Int) * (2187056187705565996681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (22879143518546768416186624762629648374555197685236535414782786145142610737408614409121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P07AtanP3 * (q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (22879143518546768416186624762629648374555197685236535414782786145142610737408614409121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22879143518546768416186624762629648374555197685236535414782786145142610737408614409121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (22879143518546768416186624762629648374555197685236535414782786145142610737408614409121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P07AtanP3 * (q11EdgeS005G006082P07AtanDown ^ 2)) = q11EdgeS005G006082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07AtanDown ^ 2) 3 q11EdgeS005G006082P07AtanP3 q11EdgeS005G006082P07AtanP4 q11EdgeS005G006082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d3e5da2e3ac0ddd8 : q11EdgeS005G006082P07AtanP5 = N3.frac (50037972401641404813348240500034986581151581368378252992178203928998597058201766562387553678353676262127401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanP5_exact : (q11EdgeS005G006082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G006082P07AtanP5 = N3.frac (50037972401641404813348240500034986581151581368378252992178203928998597058201766562387553678353676262127401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3e5da2e3ac0ddd8
  have hBridge2 : q11EdgeS005G006082P07AtanP4 = N3.frac (22879143518546768416186624762629648374555197685236535414782786145142610737408614409121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_45e6e07c249bb110
  have hBridge3 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge10 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22879143518546768416186624762629648374555197685236535414782786145142610737408614409121 : Int) * (2187056187705565996681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (50037972401641404813348240500034986581151581368378252992178203928998597058201766562387553678353676262127401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P07AtanP4 * (q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (50037972401641404813348240500034986581151581368378252992178203928998597058201766562387553678353676262127401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50037972401641404813348240500034986581151581368378252992178203928998597058201766562387553678353676262127401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (50037972401641404813348240500034986581151581368378252992178203928998597058201766562387553678353676262127401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P07AtanP4 * (q11EdgeS005G006082P07AtanDown ^ 2)) = q11EdgeS005G006082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07AtanDown ^ 2) 4 q11EdgeS005G006082P07AtanP4 q11EdgeS005G006082P07AtanP5 q11EdgeS005G006082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6217ec3cd97dba1c : q11EdgeS005G006082P07AtanP6 = N3.frac (109435857161250175221865338598652533199914418739046260559713675398495875362788537946220264754223889121337765426388317299965156081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanP6_exact : (q11EdgeS005G006082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G006082P07AtanP6 = N3.frac (109435857161250175221865338598652533199914418739046260559713675398495875362788537946220264754223889121337765426388317299965156081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6217ec3cd97dba1c
  have hBridge2 : q11EdgeS005G006082P07AtanP5 = N3.frac (50037972401641404813348240500034986581151581368378252992178203928998597058201766562387553678353676262127401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3e5da2e3ac0ddd8
  have hBridge3 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46765972541 : Int) * (46765972541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2187056187705565996681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P07AtanDown ^ 2) = (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanDown) := pow_two q11EdgeS005G006082P07AtanDown
  have hBridge10 : (q11EdgeS005G006082P07AtanDown ^ 2) = N3.frac (2187056187705565996681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50037972401641404813348240500034986581151581368378252992178203928998597058201766562387553678353676262127401 : Int) * (2187056187705565996681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (109435857161250175221865338598652533199914418739046260559713675398495875362788537946220264754223889121337765426388317299965156081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P07AtanP5 * (q11EdgeS005G006082P07AtanDown ^ 2)) = N3.frac (109435857161250175221865338598652533199914418739046260559713675398495875362788537946220264754223889121337765426388317299965156081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109435857161250175221865338598652533199914418739046260559713675398495875362788537946220264754223889121337765426388317299965156081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (109435857161250175221865338598652533199914418739046260559713675398495875362788537946220264754223889121337765426388317299965156081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P07AtanP5 * (q11EdgeS005G006082P07AtanDown ^ 2)) = q11EdgeS005G006082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P07AtanDown ^ 2) 5 q11EdgeS005G006082P07AtanP5 q11EdgeS005G006082P07AtanP6 q11EdgeS005G006082P07AtanP5_exact hBridge19
def q11EdgeS005G006082P07AtanSeries : QI := ⟨((1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Rat) / (45045 * 2 ^ 507)), ((1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G006082P07AtanShifted : QI := ⟨((1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Rat) / (45045 * 2 ^ 507)), ((1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G006082P07AtanPositive : QI := ⟨((1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Rat) / (45045 * 2 ^ 507)), ((1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G006082P07AtanValue : QI := ⟨((93307309271 : Rat) / 1099511627776), ((93307309273 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d3162eeda7e42162 : q11EdgeS005G006082P07AtanSeries.lo = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4877a7d9517016b2 : q11EdgeS005G006082P07AtanSeries.hi = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanSeries_exact : atser q11EdgeS005G006082P07AtanRatio = q11EdgeS005G006082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082P07AtanRatio q11EdgeS005G006082P07AtanDown q11EdgeS005G006082P07AtanUp q11EdgeS005G006082P07AtanH0 q11EdgeS005G006082P07AtanP6 q11EdgeS005G006082P07AtanSeries
    q11EdgeS005G006082P07AtanDown_exact q11EdgeS005G006082P07AtanUp_exact q11EdgeS005G006082P07AtanH0_exact q11EdgeS005G006082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P07AtanDown = N3.frac (46765972541) (549755813888) := by simp only [q11EdgeS005G006082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P07AtanUp = N3.frac (93531945083) (1099511627776) := by simp only [q11EdgeS005G006082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P07AtanH0 = N3.frac (8716803333597651550989397982071375077643111196879781249042057752082002856036091428183675883083995214256820312541352370317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7d6dc7b010c4b8ff
  have hBridge7 : q11EdgeS005G006082P07AtanP6 = N3.frac (109435857161250175221865338598652533199914418739046260559713675398495875362788537946220264754223889121337765426388317299965156081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6217ec3cd97dba1c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (46765972541 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G006082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (46765972541 : Int) * (8716803333597651550989397982071375077643111196879781249042057752082002856036091428183675883083995214256820312541352370317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (407649785344325035175656247411670737183169481231089494770787555388003131145667427835403259852750046586509870458279922877250085465497 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanH0) = N3.frac (407649785344325035175656247411670737183169481231089494770787555388003131145667427835403259852750046586509870458279922877250085465497) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46765972541 : Int) * (109435857161250175221865338598652533199914418739046260559713675398495875362788537946220264754223889121337765426388317299965156081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5117874291003823903657193007704251787227288570300213265864301034508245339917927178782473436233784512414710555116775203653365749540825171821 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanP6) = N3.frac (5117874291003823903657193007704251787227288570300213265864301034508245339917927178782473436233784512414710555116775203653365749540825171821) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5117874291003823903657193007704251787227288570300213265864301034508245339917927178782473436233784512414710555116775203653365749540825171821 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5117874291003823903657193007704251787227288570300213265864301034508245339917927178782473436233784512414710555116775203653365749540825171821 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanP6) / (13 : Rat)) = N3.frac (5117874291003823903657193007704251787227288570300213265864301034508245339917927178782473436233784512414710555116775203653365749540825171821) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((407649785344325035175656247411670737183169481231089494770787555388003131145667427835403259852750046586509870458279922877250085465497 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5117874291003823903657193007704251787227288570300213265864301034508245339917927178782473436233784512414710555116775203653365749540825171821 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanH0) - ((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanP6) / (13 : Rat))) = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((407649785344325035175656247411670737183169481231089494770787555388003131145667427835403259852750046586509870458279922877250085465497 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5117874291003823903657193007704251787227288570300213265864301034508245339917927178782473436233784512414710555116775203653365749540825171821 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1601659640305144055118033915496601385481168589412918981890563944248327322171121564274351903698709811061796277796292409425799817157083689331483453589492990549 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanH0) + ((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanP6) / (13 : Rat))) = N3.frac (1601659640305144055118033915496601385481168589412918981890563944248327322171121564274351903698709811061796277796292409425799817157083689331483453589492990549) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((93531945083 : Int) * 549755813888 - (46765972541 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G006082P07AtanUp - q11EdgeS005G006082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1601659640305144055118033915496601385481168589412918981890563944248327322171121564274351903698709811061796277796292409425799817157083689331483453589492990549 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanH0) + ((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P07AtanUp - q11EdgeS005G006082P07AtanDown)) = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G006082P07AtanSeries.lo = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3162eeda7e42162
  have hBridge52 : q11EdgeS005G006082P07AtanSeries.hi = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4877a7d9517016b2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanH0) - ((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanP6) / (13 : Rat))) = q11EdgeS005G006082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanH0) + ((q11EdgeS005G006082P07AtanDown * q11EdgeS005G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P07AtanUp - q11EdgeS005G006082P07AtanDown)) = q11EdgeS005G006082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f71af57781aeaa2 : q11EdgeS005G006082P07AtanShifted.lo = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_130c664644fb1275 : q11EdgeS005G006082P07AtanShifted.hi = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanShifted_exact : atanS q11EdgeS005G006082P07AtanReduced = q11EdgeS005G006082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082P07AtanReduced q11EdgeS005G006082P07AtanRatio q11EdgeS005G006082P07AtanIndex q11EdgeS005G006082P07AtanSeries q11EdgeS005G006082P07AtanShifted
    q11EdgeS005G006082P07AtanIndex_exact q11EdgeS005G006082P07AtanRatio_exact q11EdgeS005G006082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P07AtanSeries.lo = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3162eeda7e42162
  have hBridge5 : q11EdgeS005G006082P07AtanSeries.hi = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4877a7d9517016b2
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G006082P07AtanSeries.lo) = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G006082P07AtanSeries.hi) = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G006082P07AtanShifted.lo = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f71af57781aeaa2
  have hBridge17 : q11EdgeS005G006082P07AtanShifted.hi = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_130c664644fb1275
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G006082P07AtanSeries.lo) = q11EdgeS005G006082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G006082P07AtanSeries.hi) = q11EdgeS005G006082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G006082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d7ac2e459e5f0bf1 : q11EdgeS005G006082P07AtanPositive.lo = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ec681fba42fad13 : q11EdgeS005G006082P07AtanPositive.hi = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P07AtanPositive_exact : atanP q11EdgeS005G006082P07AtanMagnitude = q11EdgeS005G006082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082P07AtanMagnitude q11EdgeS005G006082P07AtanReduced q11EdgeS005G006082P07AtanShifted q11EdgeS005G006082P07AtanPositive
    q11EdgeS005G006082P07AtanReduced_exact q11EdgeS005G006082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P07AtanMagnitude = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1329563226981250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (113101700417025863987 : Int) * 1 ≤ (1 : Int) * 1329563226981250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P07AtanShifted.lo = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f71af57781aeaa2
  have hBridge10 : q11EdgeS005G006082P07AtanShifted.hi = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_130c664644fb1275
  have hBridge11 : q11EdgeS005G006082P07AtanPositive.lo = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7ac2e459e5f0bf1
  have hBridge12 : q11EdgeS005G006082P07AtanPositive.hi = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ec681fba42fad13
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082P07AtanShifted.lo = q11EdgeS005G006082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082P07AtanShifted.hi = q11EdgeS005G006082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082P07AtanValue_exact : atanI q11EdgeS005G006082P07AtanArgument = q11EdgeS005G006082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082P07AtanArgument q11EdgeS005G006082P07AtanMagnitude q11EdgeS005G006082P07AtanPositive q11EdgeS005G006082P07AtanValue
    q11EdgeS005G006082P07AtanMagnitude_exact q11EdgeS005G006082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P07AtanArgument = N3.frac (113101700417025863987) (1329563226981250000000) := by simp only [q11EdgeS005G006082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1329563226981250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1329563226981250000000 ≤ (113101700417025863987 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P07AtanPositive.lo = N3.frac (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7ac2e459e5f0bf1
  have hBridge10 : q11EdgeS005G006082P07AtanPositive.hi = N3.frac (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ec681fba42fad13
  have hInt11 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (93307309271 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) ≤ (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2122325919666551354319175363425482426168060024594910272222711114720584724746634147583368990410314682053899204263499812085474156013002917767810417520787062784 rfl
  have hInt13 : (1601659640305108588249197258996949041133625198948033496780771763770394882564952422134146272463360848520883177669621375481652857904922371506839135671052271019 : Int) * 1099511627776 < ((93307309271 : Int)+1) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16751258711716707594128073262955215661716566018798350968388470923793379673211582213980394377118690471080397203611820942936630333089001246083349073712933502975 rfl
  have hBridge14 : (rdn q11EdgeS005G006082P07AtanPositive.lo) = N3.frac (93307309271) 1099511627776 := root129_rdn_cert (93307309271 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((93307309273 : Int)-1) * ((45045 * 2 ^ 507 : Nat) : Int) < (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2161322154353261429709294875087388343004257127097920706590577433054430570905644162523496545162526399692439528261472447190108363528960240501809955711760728063 rfl
  have hInt17 : (1601659640322309480343739954322600414682344514247201892454082453219329607967792080628738664240496821366055920843276589615297346616107792610838133864349172309 : Int) * 1099511627776 ≤ (93307309273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16712262477029997518737953751293309744880368916295340534020604605459533827052572199040266822366478753441856879613848307831996125573043923349349535521959837696 rfl
  have hBridge18 : (rup q11EdgeS005G006082P07AtanPositive.hi) = N3.frac (93307309273) 1099511627776 := root129_rup_cert (93307309273 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082P07AtanValue.lo = N3.frac (93307309271) (1099511627776) := by simp only [q11EdgeS005G006082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082P07AtanValue.hi = N3.frac (93307309273) (1099511627776) := by simp only [q11EdgeS005G006082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (93307309271 : Int) * 1099511627776 = (93307309271 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082P07AtanPositive.lo) = q11EdgeS005G006082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (93307309273 : Int) * 1099511627776 = (93307309273 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082P07AtanPositive.hi) = q11EdgeS005G006082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082P07 : EV := ⟨⟨((14300494155 : Rat) / 1099511627776), ((14300494159 : Rat) / 1099511627776)⟩, ⟨((74929831071 : Rat) / 549755813888), ((299719324309 : Rat) / 2199023255552)⟩, ⟨((93307309271 : Rat) / 1099511627776), ((93307309273 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G006082P07AtU_exact : edge q11EdgeS005G006082P07U q11EdgeS005G006082Y = q11EdgeS005G006082P07 := by
  refine q11Edge082_exact q11EdgeS005G006082P07U q11EdgeS005G006082Y q11EdgeS005G006082P07LogArgument q11EdgeS005G006082P07AtanArgument q11EdgeS005G006082P07LogValue q11EdgeS005G006082P07AtanValue q11EdgeS005G006082P07
    q11EdgeS005G006082P07LogArgument_exact q11EdgeS005G006082P07AtanArgument_exact q11EdgeS005G006082P07LogValue_exact q11EdgeS005G006082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P07U = N3.frac (113101700417025863987) (1164345435683009830625) := by simp only [q11EdgeS005G006082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1164345435683009830625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1164345435683009830625 ≤ (113101700417025863987 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082P07LogValue.lo = N3.frac (74929831071) (274877906944) := by simp only [q11EdgeS005G006082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082P07LogValue.hi = N3.frac (299719324309) (1099511627776) := by simp only [q11EdgeS005G006082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (74929831071 : Int) * (549755813888 : Int) = (74929831071 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.lo) = N3.frac (74929831071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (299719324309 : Int) * (2199023255552 : Int) = (299719324309 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.hi) = N3.frac (299719324309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082P07AtanValue.lo = N3.frac (93307309271) (1099511627776) := by simp only [q11EdgeS005G006082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082P07AtanValue.hi = N3.frac (93307309273) (1099511627776) := by simp only [q11EdgeS005G006082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((74929831071 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-474825982817 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.lo) - (1 : Rat)) = N3.frac (-474825982817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1164345435683009830625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (640105672640691026608751902720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (113101700417025863987 : Int) * (-474825982817 : Int) * (640105672640691026608751902720000 : Int) = (-53703626058788204627735841111379 : Int) * 1164345435683009830625 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.lo) - (1 : Rat))) = N3.frac (-53703626058788204627735841111379) (640105672640691026608751902720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (93307309271 : Int) * (16002641816017275665218797568 : Int) = (1550724590191103318352109375 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082P07AtanValue.lo) = N3.frac (1550724590191103318352109375) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (640105672640691026608751902720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (640105672640691026608751902720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-53703626058788204627735841111379 : Int) * 16002641816017275665218797568 + (1550724590191103318352109375 : Int) * 640105672640691026608751902720000) * (640105672640691026608751902720000 : Int) = (8325357548855928106348533888621 : Int) * 640105672640691026608751902720000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P07AtanValue.lo)) = N3.frac (8325357548855928106348533888621) (640105672640691026608751902720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((299719324309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1899303931243 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1899303931243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1164345435683009830625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (48309862086089888800660520960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (113101700417025863987 : Int) * (-1899303931243 : Int) * (48309862086089888800660520960000 : Int) = (-4053103853440099547179579581997 : Int) * 1164345435683009830625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.hi) - (1 : Rat))) = N3.frac (-4053103853440099547179579581997) (48309862086089888800660520960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (93307309273 : Int) * (16002641816017275665218797568 : Int) = (1550724590224342399026640625 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082P07AtanValue.hi) = N3.frac (1550724590224342399026640625) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (48309862086089888800660520960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2560422690562764106435007610880000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4053103853440099547179579581997 : Int) * 16002641816017275665218797568 + (1550724590224342399026640625 : Int) * 48309862086089888800660520960000) * (2560422690562764106435007610880000 : Int) = (33301430203569507843744782154159 : Int) * 48309862086089888800660520960000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P07AtanValue.hi)) = N3.frac (33301430203569507843744782154159) (2560422690562764106435007610880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (640105672640691026608751902720000 : Nat) := by decide +kernel
  have hInt79 : (14300494155 : Int) * 640105672640691026608751902720000 ≤ (8325357548855928106348533888621 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8325357548855928106348533888621 : Int) * 1099511627776 < ((14300494155 : Int)+1) * 640105672640691026608751902720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P07AtanValue.lo))) = N3.frac (14300494155) 1099511627776 := root129_rdn_cert (14300494155 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2560422690562764106435007610880000 : Nat) := by decide +kernel
  have hInt83 : ((14300494159 : Int)-1) * 2560422690562764106435007610880000 < (33301430203569507843744782154159 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (33301430203569507843744782154159 : Int) * 1099511627776 ≤ (14300494159 : Int) * 2560422690562764106435007610880000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P07AtanValue.hi))) = N3.frac (14300494159) 1099511627776 := root129_rup_cert (14300494159 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082P07.g.lo = N3.frac (14300494155) (1099511627776) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (14300494155 : Int) * 1099511627776 = (14300494155 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P07AtanValue.lo))) = q11EdgeS005G006082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082P07.g.hi = N3.frac (14300494159) (1099511627776) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (14300494159 : Int) * 1099511627776 = (14300494159 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P07AtanValue.hi))) = q11EdgeS005G006082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082P07.l.lo = N3.frac (74929831071) (549755813888) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (74929831071 : Int) * 549755813888 = (74929831071 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.lo) = q11EdgeS005G006082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082P07.l.hi = N3.frac (299719324309) (2199023255552) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (299719324309 : Int) * 2199023255552 = (299719324309 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P07LogValue.hi) = q11EdgeS005G006082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082P07.a.lo = N3.frac (93307309271) (1099511627776) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (93307309271 : Int) * 1099511627776 = (93307309271 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082P07AtanValue.lo = q11EdgeS005G006082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082P07.a.hi = N3.frac (93307309273) (1099511627776) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (93307309273 : Int) * 1099511627776 = (93307309273 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082P07AtanValue.hi = q11EdgeS005G006082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082P07_exact : edge (q11EdgeS005G006082X - pinnedEdge 7) q11EdgeS005G006082Y = q11EdgeS005G006082P07 := by
  rw [q11EdgeS005G006082P07U_exact]
  exact q11EdgeS005G006082P07AtU_exact

end Li2Lean.P0.Q11Data
end
