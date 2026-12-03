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

def q11EdgeS005G006082P03U : Rat := ((1390548836517061558599 : Rat) / 2328690871366019661250)
def q11EdgeS005G006082P03LogArgument : Rat := ((9004579564902133225119129386908827110842801 : Rat) / 5422801174383431928652745289921564751562500)
def q11EdgeS005G006082P03AtanArgument : Rat := ((1390548836517061558599 : Rat) / 2659126453962500000000)
theorem q11EdgeS005G006082P03U_exact : q11EdgeS005G006082X - pinnedEdge 3 = q11EdgeS005G006082P03U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2328690871366019661250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 32 - (20 : Int) * 9314763485464078645000) * (2328690871366019661250 : Int) = (1390548836517061558599 : Int) * 9314763485464078645000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - pinnedEdge 3) = N3.frac (1390548836517061558599) (2328690871366019661250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082P03U = N3.frac (1390548836517061558599) (2328690871366019661250) := by simp only [q11EdgeS005G006082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2328690871366019661250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2328690871366019661250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1390548836517061558599 : Int) * 2328690871366019661250 = (1390548836517061558599 : Int) * 2328690871366019661250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - pinnedEdge 3) = q11EdgeS005G006082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082P03LogArgument_exact : q11EdgeS005G006082P03U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082P03LogArgument := by
  have hBridge1 : q11EdgeS005G006082P03U = N3.frac (1390548836517061558599) (2328690871366019661250) := by simp only [q11EdgeS005G006082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2328690871366019661250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2328690871366019661250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5422801174383431928652745289921564751562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1390548836517061558599 : Int) * (1390548836517061558599 : Int) * (5422801174383431928652745289921564751562500 : Int) = (1933626066738953593167723136908827110842801 : Int) * 2328690871366019661250 * 2328690871366019661250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P03U * q11EdgeS005G006082P03U) = N3.frac (1933626066738953593167723136908827110842801) (5422801174383431928652745289921564751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03U ^ 2) = (q11EdgeS005G006082P03U * q11EdgeS005G006082P03U) := pow_two q11EdgeS005G006082P03U
  have hBridge8 : (q11EdgeS005G006082P03U ^ 2) = N3.frac (1933626066738953593167723136908827110842801) (5422801174383431928652745289921564751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2127301163170000000 : Int) * (2127301163170000000 : Int) * (3470592751605396434337756985549801441 : Int) = (4525410238824434964448900000000000000 : Int) * 1862952697092815729 * 1862952697092815729 := by decide +kernel
  have hBridge14 : (q11EdgeS005G006082Y * q11EdgeS005G006082Y) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G006082Y ^ 2) = (q11EdgeS005G006082Y * q11EdgeS005G006082Y) := pow_two q11EdgeS005G006082Y
  have hBridge16 : (q11EdgeS005G006082Y ^ 2) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := hBridge15.trans hBridge14
  have hInt17 : (5422801174383431928652745289921564751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5422801174383431928652745289921564751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1933626066738953593167723136908827110842801 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 5422801174383431928652745289921564751562500) * (5422801174383431928652745289921564751562500 : Int) = (9004579564902133225119129386908827110842801 : Int) * 5422801174383431928652745289921564751562500 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082P03U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (9004579564902133225119129386908827110842801) (5422801174383431928652745289921564751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082P03LogArgument = N3.frac (9004579564902133225119129386908827110842801) (5422801174383431928652745289921564751562500) := by simp only [q11EdgeS005G006082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (5422801174383431928652745289921564751562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5422801174383431928652745289921564751562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9004579564902133225119129386908827110842801 : Int) * 5422801174383431928652745289921564751562500 = (9004579564902133225119129386908827110842801 : Int) * 5422801174383431928652745289921564751562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082P03U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082P03AtanArgument_exact : q11EdgeS005G006082P03U / q11EdgeS005G006082Y = q11EdgeS005G006082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G006082P03U = N3.frac (1390548836517061558599) (2328690871366019661250) := by simp only [q11EdgeS005G006082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2328690871366019661250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1390548836517061558599 : Int) * 1862952697092815729 * (2659126453962500000000 : Int) = (1390548836517061558599 : Int) * 2328690871366019661250 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P03U / q11EdgeS005G006082Y) = N3.frac (1390548836517061558599) (2659126453962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082P03AtanArgument = N3.frac (1390548836517061558599) (2659126453962500000000) := by simp only [q11EdgeS005G006082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1390548836517061558599 : Int) * 2659126453962500000000 = (1390548836517061558599 : Int) * 2659126453962500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P03U / q11EdgeS005G006082Y) = q11EdgeS005G006082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082P03LogK : Int := 1
def q11EdgeS005G006082P03LogDown : Rat := ((912871375555 : Rat) / 1099511627776)
def q11EdgeS005G006082P03LogUp : Rat := ((228217843889 : Rat) / 274877906944)
def q11EdgeS005G006082P03LogY : Rat := ((-186640252221 : Rat) / 2012383003331)
theorem q11EdgeS005G006082P03LogK_exact : logRed q11EdgeS005G006082P03LogArgument = q11EdgeS005G006082P03LogK := by
  have hBridge1 : q11EdgeS005G006082P03LogArgument = N3.frac (9004579564902133225119129386908827110842801) (5422801174383431928652745289921564751562500) := by simp only [q11EdgeS005G006082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5422801174383431928652745289921564751562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1673447775747479624593410315373963655690299 : Int) * 9004579564902133225119129386908827110842801 + (2778765652631544410309815313058053352744371 : Int) * 5422801174383431928652745289921564751562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082P03LogArgument.num = (9004579564902133225119129386908827110842801 : Int) ∧ q11EdgeS005G006082P03LogArgument.den = (5422801174383431928652745289921564751562500 : Nat) := N3.canonical hInt2 (-1673447775747479624593410315373963655690299) (2778765652631544410309815313058053352744371) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9004579564902133225119129386908827110842801 := by decide +kernel
  have hInt6 : (9004579564902133225119129386908827110842801 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 9004579564902133225119129386908827110842801 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 5422801174383431928652745289921564751562500 := by decide +kernel
  have hInt9 : (5422801174383431928652745289921564751562500 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 5422801174383431928652745289921564751562500 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (5422801174383431928652745289921564751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10845602348766863857305490579843129503125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9004579564902133225119129386908827110842801 : Int) * 1 * (10845602348766863857305490579843129503125000 : Int) = (9004579564902133225119129386908827110842801 : Int) * 5422801174383431928652745289921564751562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P03LogArgument / pow2z (1 : Int)) = N3.frac (9004579564902133225119129386908827110842801) (10845602348766863857305490579843129503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10845602348766863857305490579843129503125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (9004579564902133225119129386908827110842801 : Int) * 3 ≤ (4 : Int) * 10845602348766863857305490579843129503125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (10845602348766863857305490579843129503125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 10845602348766863857305490579843129503125000 ≤ (9004579564902133225119129386908827110842801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G006082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 141 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9004579564902133225119129386908827110842801 : Int) - (Nat.log2 5422801174383431928652745289921564751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G006082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G006082P03LogDown_exact : rdn (q11EdgeS005G006082P03LogArgument / pow2z q11EdgeS005G006082P03LogK) = q11EdgeS005G006082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P03LogArgument = N3.frac (9004579564902133225119129386908827110842801) (5422801174383431928652745289921564751562500) := by simp only [q11EdgeS005G006082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5422801174383431928652745289921564751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10845602348766863857305490579843129503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9004579564902133225119129386908827110842801 : Int) * 1 * (10845602348766863857305490579843129503125000 : Int) = (9004579564902133225119129386908827110842801 : Int) * 5422801174383431928652745289921564751562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P03LogArgument / pow2z q11EdgeS005G006082P03LogK) = N3.frac (9004579564902133225119129386908827110842801) (10845602348766863857305490579843129503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10845602348766863857305490579843129503125000 : Nat) := by decide +kernel
  have hInt17 : (912871375555 : Int) * 10845602348766863857305490579843129503125000 ≤ (9004579564902133225119129386908827110842801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9004579564902133225119129386908827110842801 : Int) * 1099511627776 < ((912871375555 : Int)+1) * 10845602348766863857305490579843129503125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082P03LogArgument / pow2z q11EdgeS005G006082P03LogK)) = N3.frac (912871375555) 1099511627776 := root129_rdn_cert (912871375555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P03LogDown = N3.frac (912871375555) (1099511627776) := by simp only [q11EdgeS005G006082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (912871375555 : Int) * 1099511627776 = (912871375555 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082P03LogArgument / pow2z q11EdgeS005G006082P03LogK)) = q11EdgeS005G006082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P03LogUp_exact : rup (q11EdgeS005G006082P03LogArgument / pow2z q11EdgeS005G006082P03LogK) = q11EdgeS005G006082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P03LogArgument = N3.frac (9004579564902133225119129386908827110842801) (5422801174383431928652745289921564751562500) := by simp only [q11EdgeS005G006082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5422801174383431928652745289921564751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10845602348766863857305490579843129503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9004579564902133225119129386908827110842801 : Int) * 1 * (10845602348766863857305490579843129503125000 : Int) = (9004579564902133225119129386908827110842801 : Int) * 5422801174383431928652745289921564751562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P03LogArgument / pow2z q11EdgeS005G006082P03LogK) = N3.frac (9004579564902133225119129386908827110842801) (10845602348766863857305490579843129503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10845602348766863857305490579843129503125000 : Nat) := by decide +kernel
  have hInt17 : ((912871375556 : Int)-1) * 10845602348766863857305490579843129503125000 < (9004579564902133225119129386908827110842801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9004579564902133225119129386908827110842801 : Int) * 1099511627776 ≤ (912871375556 : Int) * 10845602348766863857305490579843129503125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082P03LogArgument / pow2z q11EdgeS005G006082P03LogK)) = N3.frac (912871375556) 1099511627776 := root129_rup_cert (912871375556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P03LogUp = N3.frac (228217843889) (274877906944) := by simp only [q11EdgeS005G006082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (912871375556 : Int) * 274877906944 = (228217843889 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082P03LogArgument / pow2z q11EdgeS005G006082P03LogK)) = q11EdgeS005G006082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P03LogY_exact : logCoordinate q11EdgeS005G006082P03LogDown = q11EdgeS005G006082P03LogY := by
  have hBridge1 : q11EdgeS005G006082P03LogDown = N3.frac (912871375555) (1099511627776) := by simp only [q11EdgeS005G006082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((912871375555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-186640252221 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082P03LogDown - (1 : Rat)) = N3.frac (-186640252221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((912871375555 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2012383003331 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P03LogDown + (1 : Rat)) = N3.frac (2012383003331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-186640252221 : Int) * 1099511627776 * (2012383003331 : Int) = (-186640252221 : Int) * 1099511627776 * (2012383003331 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082P03LogDown - (1 : Rat)) / (q11EdgeS005G006082P03LogDown + (1 : Rat))) = N3.frac (-186640252221) (2012383003331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082P03LogDown = ((q11EdgeS005G006082P03LogDown - (1 : Rat)) / (q11EdgeS005G006082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082P03LogDown = N3.frac (-186640252221) (2012383003331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-186640252221 : Int) * 2012383003331 = (-186640252221 : Int) * 2012383003331 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082P03LogDown = q11EdgeS005G006082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082P03LogH0 : Rat := ((420549421392741533579860984864475490898490110172677504124120553770622488542140187379550659007722500566092264480327670342903532 : Rat) / 419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385)
def q11EdgeS005G006082P03LogH1 : Rat := ((104086717237576940824396476164639291111721290315199448075224733339679105965429705953421155027974913601 : Rat) / 310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355)
def q11EdgeS005G006082P03LogH2 : Rat := ((5145559918336854267346002396687850640610275505383830140564436891731137520992 : Rat) / 25569637618947763773546382578528462109659083272322179230608274029179146740185)
def q11EdgeS005G006082P03LogH3 : Rat := ((181614884650958313162822016412663174985134433531751 : Rat) / 1262796261725214972256352042981785037415764614663517)
def q11EdgeS005G006082P03LogH4 : Rat := ((44860050126792517586946740 : Rat) / 400918849857454060152460539)
def q11EdgeS005G006082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P03LogP1 : Rat := ((34834583749118495432841 : Rat) / 4049685352095495557095561)
def q11EdgeS005G006082P03LogP2 : Rat := ((1213448224974350373159361680169422175941331281 : Rat) / 16399951450976817821511065493269935550854085904721)
def q11EdgeS005G006082P03LogP3 : Rat := ((42269963818088189523337664964833397727729062105498984575763867999321 : Rat) / 66414643166098087723497097606567434051062553954083582417164348127738043481)
def q11EdgeS005G006082P03LogP4 : Rat := ((1472456594693401636677288049226270071059810488002426612721071768454119571931216930589100961 : Rat) / 268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841)
def q11EdgeS005G006082P03LogP5 : Rat := ((51292412564789127672056440167594072509652253019607285627433842274187285368502402064218316517040905760490744060201 : Rat) / 1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801)
def q11EdgeS005G006082P03LogP6 : Rat := ((1786749841182484673045227306712254453251700696881665313151357405227293504484430797594922901253199178666638460984988073267536667256461041 : Rat) / 4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361)
theorem q11EdgeS005G006082P03LogH6_exact : hsum (q11EdgeS005G006082P03LogY ^ 2) 6 0 = q11EdgeS005G006082P03LogH6 := by
  have hBridge1 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge8 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082P03LogH5_exact : hsum (q11EdgeS005G006082P03LogY ^ 2) 5 1 = q11EdgeS005G006082P03LogH5 := by
  have hBridge1 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge8 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34834583749118495432841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4049685352095495557095561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH6)) = q11EdgeS005G006082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 5 0 q11EdgeS005G006082P03LogH6 q11EdgeS005G006082P03LogH5 q11EdgeS005G006082P03LogH6_exact hBridge32
theorem q11EdgeS005G006082P03LogH4_exact : hsum (q11EdgeS005G006082P03LogY ^ 2) 4 2 = q11EdgeS005G006082P03LogH4 := by
  have hBridge1 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge8 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P03LogH4 = N3.frac (44860050126792517586946740) (400918849857454060152460539) := by simp only [q11EdgeS005G006082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44546538873050451128051171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34834583749118495432841 : Int) * (1 : Int) * (44546538873050451128051171 : Int) = (34834583749118495432841 : Int) * 4049685352095495557095561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH5) = N3.frac (34834583749118495432841) (44546538873050451128051171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44546538873050451128051171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (400918849857454060152460539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44546538873050451128051171 + (34834583749118495432841 : Int) * 9) * (400918849857454060152460539 : Int) = (44860050126792517586946740 : Int) * 9 * 44546538873050451128051171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH5)) = N3.frac (44860050126792517586946740) (400918849857454060152460539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (400918849857454060152460539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (400918849857454060152460539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44860050126792517586946740 : Int) * 400918849857454060152460539 = (44860050126792517586946740 : Int) * 400918849857454060152460539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH5)) = q11EdgeS005G006082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 4 1 q11EdgeS005G006082P03LogH5 q11EdgeS005G006082P03LogH4 q11EdgeS005G006082P03LogH5_exact hBridge32
theorem q11EdgeS005G006082P03LogH3_exact : hsum (q11EdgeS005G006082P03LogY ^ 2) 3 3 = q11EdgeS005G006082P03LogH3 := by
  have hBridge1 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge8 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P03LogH3 = N3.frac (181614884650958313162822016412663174985134433531751) (1262796261725214972256352042981785037415764614663517) := by simp only [q11EdgeS005G006082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P03LogH4 = N3.frac (44860050126792517586946740) (400918849857454060152460539) := by simp only [q11EdgeS005G006082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (400918849857454060152460539 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (180399465960744996036621720425969291059394944951931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34834583749118495432841 : Int) * (44860050126792517586946740 : Int) * (180399465960744996036621720425969291059394944951931 : Int) = (173631241459045303742899426670554846534212654260 : Int) * 4049685352095495557095561 * 400918849857454060152460539 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH4) = N3.frac (173631241459045303742899426670554846534212654260) (180399465960744996036621720425969291059394944951931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180399465960744996036621720425969291059394944951931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1262796261725214972256352042981785037415764614663517 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 180399465960744996036621720425969291059394944951931 + (173631241459045303742899426670554846534212654260 : Int) * 7) * (1262796261725214972256352042981785037415764614663517 : Int) = (181614884650958313162822016412663174985134433531751 : Int) * 7 * 180399465960744996036621720425969291059394944951931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH4)) = N3.frac (181614884650958313162822016412663174985134433531751) (1262796261725214972256352042981785037415764614663517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1262796261725214972256352042981785037415764614663517 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1262796261725214972256352042981785037415764614663517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (181614884650958313162822016412663174985134433531751 : Int) * 1262796261725214972256352042981785037415764614663517 = (181614884650958313162822016412663174985134433531751 : Int) * 1262796261725214972256352042981785037415764614663517 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH4)) = q11EdgeS005G006082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 3 2 q11EdgeS005G006082P03LogH4 q11EdgeS005G006082P03LogH3 q11EdgeS005G006082P03LogH4_exact hBridge32
theorem q11EdgeS005G006082P03LogH2_exact : hsum (q11EdgeS005G006082P03LogY ^ 2) 2 4 = q11EdgeS005G006082P03LogH2 := by
  have hBridge1 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge8 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P03LogH2 = N3.frac (5145559918336854267346002396687850640610275505383830140564436891731137520992) (25569637618947763773546382578528462109659083272322179230608274029179146740185) := by simp only [q11EdgeS005G006082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P03LogH3 = N3.frac (181614884650958313162822016412663174985134433531751) (1262796261725214972256352042981785037415764614663517) := by simp only [q11EdgeS005G006082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1262796261725214972256352042981785037415764614663517 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5113927523789552754709276515705692421931816654464435846121654805835829348037 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34834583749118495432841 : Int) * (181614884650958313162822016412663174985134433531751 : Int) * (5113927523789552754709276515705692421931816654464435846121654805835829348037 : Int) = (6326478909460302527345176196431643735691770183878858888556417179061634591 : Int) * 4049685352095495557095561 * 1262796261725214972256352042981785037415764614663517 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH3) = N3.frac (6326478909460302527345176196431643735691770183878858888556417179061634591) (5113927523789552754709276515705692421931816654464435846121654805835829348037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5113927523789552754709276515705692421931816654464435846121654805835829348037 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25569637618947763773546382578528462109659083272322179230608274029179146740185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5113927523789552754709276515705692421931816654464435846121654805835829348037 + (6326478909460302527345176196431643735691770183878858888556417179061634591 : Int) * 5) * (25569637618947763773546382578528462109659083272322179230608274029179146740185 : Int) = (5145559918336854267346002396687850640610275505383830140564436891731137520992 : Int) * 5 * 5113927523789552754709276515705692421931816654464435846121654805835829348037 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH3)) = N3.frac (5145559918336854267346002396687850640610275505383830140564436891731137520992) (25569637618947763773546382578528462109659083272322179230608274029179146740185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25569637618947763773546382578528462109659083272322179230608274029179146740185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25569637618947763773546382578528462109659083272322179230608274029179146740185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5145559918336854267346002396687850640610275505383830140564436891731137520992 : Int) * 25569637618947763773546382578528462109659083272322179230608274029179146740185 = (5145559918336854267346002396687850640610275505383830140564436891731137520992 : Int) * 25569637618947763773546382578528462109659083272322179230608274029179146740185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH3)) = q11EdgeS005G006082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 2 3 q11EdgeS005G006082P03LogH3 q11EdgeS005G006082P03LogH2 q11EdgeS005G006082P03LogH3_exact hBridge32
theorem q11EdgeS005G006082P03LogH1_exact : hsum (q11EdgeS005G006082P03LogY ^ 2) 1 5 = q11EdgeS005G006082P03LogH1 := by
  have hBridge1 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge8 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P03LogH1 = N3.frac (104086717237576940824396476164639291111721290315199448075224733339679105965429705953421155027974913601) (310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355) := by simp only [q11EdgeS005G006082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P03LogH2 = N3.frac (5145559918336854267346002396687850640610275505383830140564436891731137520992) (25569637618947763773546382578528462109659083272322179230608274029179146740185) := by simp only [q11EdgeS005G006082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25569637618947763773546382578528462109659083272322179230608274029179146740185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (103548986923842703396040061216818203644208944836773403859773878231635959484266998415361089299683818785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34834583749118495432841 : Int) * (5145559918336854267346002396687850640610275505383830140564436891731137520992 : Int) * (103548986923842703396040061216818203644208944836773403859773878231635959484266998415361089299683818785 : Int) = (179243437911412476118804982607029155837448492808681405150285036014382160387569179353355242763698272 : Int) * 4049685352095495557095561 * 25569637618947763773546382578528462109659083272322179230608274029179146740185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH2) = N3.frac (179243437911412476118804982607029155837448492808681405150285036014382160387569179353355242763698272) (103548986923842703396040061216818203644208944836773403859773878231635959484266998415361089299683818785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (103548986923842703396040061216818203644208944836773403859773878231635959484266998415361089299683818785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 103548986923842703396040061216818203644208944836773403859773878231635959484266998415361089299683818785 + (179243437911412476118804982607029155837448492808681405150285036014382160387569179353355242763698272 : Int) * 3) * (310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355 : Int) = (104086717237576940824396476164639291111721290315199448075224733339679105965429705953421155027974913601 : Int) * 3 * 103548986923842703396040061216818203644208944836773403859773878231635959484266998415361089299683818785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH2)) = N3.frac (104086717237576940824396476164639291111721290315199448075224733339679105965429705953421155027974913601) (310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (104086717237576940824396476164639291111721290315199448075224733339679105965429705953421155027974913601 : Int) * 310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355 = (104086717237576940824396476164639291111721290315199448075224733339679105965429705953421155027974913601 : Int) * 310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH2)) = q11EdgeS005G006082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 1 4 q11EdgeS005G006082P03LogH2 q11EdgeS005G006082P03LogH1 q11EdgeS005G006082P03LogH2_exact hBridge32
theorem q11EdgeS005G006082P03LogH0_exact : hsum (q11EdgeS005G006082P03LogY ^ 2) 0 6 = q11EdgeS005G006082P03LogH0 := by
  have hBridge1 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge8 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P03LogH0 = N3.frac (420549421392741533579860984864475490898490110172677504124120553770622488542140187379550659007722500566092264480327670342903532) (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385) := by simp only [q11EdgeS005G006082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P03LogH1 = N3.frac (104086717237576940824396476164639291111721290315199448075224733339679105965429705953421155027974913601) (310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355) := by simp only [q11EdgeS005G006082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34834583749118495432841 : Int) * (104086717237576940824396476164639291111721290315199448075224733339679105965429705953421155027974913601 : Int) * (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 : Int) = (1208605822927729891863573868923545734140990225136692199999815801812720780214546889982770205359938186684959906999946690990147 : Int) * 4049685352095495557095561 * 310646960771528110188120183650454610932626834510320211579321634694907878452800995246083267899051456355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH1) = N3.frac (1208605822927729891863573868923545734140990225136692199999815801812720780214546889982770205359938186684959906999946690990147) (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 + (1208605822927729891863573868923545734140990225136692199999815801812720780214546889982770205359938186684959906999946690990147 : Int) * 1) * (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 : Int) = (420549421392741533579860984864475490898490110172677504124120553770622488542140187379550659007722500566092264480327670342903532 : Int) * 1 * 419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH1)) = N3.frac (420549421392741533579860984864475490898490110172677504124120553770622488542140187379550659007722500566092264480327670342903532) (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (420549421392741533579860984864475490898490110172677504124120553770622488542140187379550659007722500566092264480327670342903532 : Int) * 419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 = (420549421392741533579860984864475490898490110172677504124120553770622488542140187379550659007722500566092264480327670342903532 : Int) * 419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P03LogY ^ 2) * q11EdgeS005G006082P03LogH1)) = q11EdgeS005G006082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 0 5 q11EdgeS005G006082P03LogH1 q11EdgeS005G006082P03LogH0 q11EdgeS005G006082P03LogH1_exact hBridge32
theorem q11EdgeS005G006082P03LogP0_exact : (q11EdgeS005G006082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P03LogP0 := by
  have hBridge1 : q11EdgeS005G006082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082P03LogP1_exact : (q11EdgeS005G006082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P03LogP1 := by
  have hBridge1 : q11EdgeS005G006082P03LogP1 = N3.frac (34834583749118495432841) (4049685352095495557095561) := by simp only [q11EdgeS005G006082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge10 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (34834583749118495432841 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 1 * 4049685352095495557095561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P03LogP0 * (q11EdgeS005G006082P03LogY ^ 2)) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34834583749118495432841 : Int) * 4049685352095495557095561 = (34834583749118495432841 : Int) * 4049685352095495557095561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P03LogP0 * (q11EdgeS005G006082P03LogY ^ 2)) = q11EdgeS005G006082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 0 q11EdgeS005G006082P03LogP0 q11EdgeS005G006082P03LogP1 q11EdgeS005G006082P03LogP0_exact hBridge19
theorem q11EdgeS005G006082P03LogP2_exact : (q11EdgeS005G006082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P03LogP2 := by
  have hBridge1 : q11EdgeS005G006082P03LogP2 = N3.frac (1213448224974350373159361680169422175941331281) (16399951450976817821511065493269935550854085904721) := by simp only [q11EdgeS005G006082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P03LogP1 = N3.frac (34834583749118495432841) (4049685352095495557095561) := by simp only [q11EdgeS005G006082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge10 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge9.trans hBridge8
  have hInt11 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16399951450976817821511065493269935550854085904721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34834583749118495432841 : Int) * (34834583749118495432841 : Int) * (16399951450976817821511065493269935550854085904721 : Int) = (1213448224974350373159361680169422175941331281 : Int) * 4049685352095495557095561 * 4049685352095495557095561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P03LogP1 * (q11EdgeS005G006082P03LogY ^ 2)) = N3.frac (1213448224974350373159361680169422175941331281) (16399951450976817821511065493269935550854085904721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16399951450976817821511065493269935550854085904721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16399951450976817821511065493269935550854085904721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1213448224974350373159361680169422175941331281 : Int) * 16399951450976817821511065493269935550854085904721 = (1213448224974350373159361680169422175941331281 : Int) * 16399951450976817821511065493269935550854085904721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P03LogP1 * (q11EdgeS005G006082P03LogY ^ 2)) = q11EdgeS005G006082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 1 q11EdgeS005G006082P03LogP1 q11EdgeS005G006082P03LogP2 q11EdgeS005G006082P03LogP1_exact hBridge19
theorem q11EdgeS005G006082P03LogP3_exact : (q11EdgeS005G006082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P03LogP3 := by
  have hBridge1 : q11EdgeS005G006082P03LogP3 = N3.frac (42269963818088189523337664964833397727729062105498984575763867999321) (66414643166098087723497097606567434051062553954083582417164348127738043481) := by simp only [q11EdgeS005G006082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P03LogP2 = N3.frac (1213448224974350373159361680169422175941331281) (16399951450976817821511065493269935550854085904721) := by simp only [q11EdgeS005G006082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge10 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge9.trans hBridge8
  have hInt11 : (16399951450976817821511065493269935550854085904721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66414643166098087723497097606567434051062553954083582417164348127738043481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1213448224974350373159361680169422175941331281 : Int) * (34834583749118495432841 : Int) * (66414643166098087723497097606567434051062553954083582417164348127738043481 : Int) = (42269963818088189523337664964833397727729062105498984575763867999321 : Int) * 16399951450976817821511065493269935550854085904721 * 4049685352095495557095561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P03LogP2 * (q11EdgeS005G006082P03LogY ^ 2)) = N3.frac (42269963818088189523337664964833397727729062105498984575763867999321) (66414643166098087723497097606567434051062553954083582417164348127738043481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66414643166098087723497097606567434051062553954083582417164348127738043481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66414643166098087723497097606567434051062553954083582417164348127738043481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42269963818088189523337664964833397727729062105498984575763867999321 : Int) * 66414643166098087723497097606567434051062553954083582417164348127738043481 = (42269963818088189523337664964833397727729062105498984575763867999321 : Int) * 66414643166098087723497097606567434051062553954083582417164348127738043481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P03LogP2 * (q11EdgeS005G006082P03LogY ^ 2)) = q11EdgeS005G006082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 2 q11EdgeS005G006082P03LogP2 q11EdgeS005G006082P03LogP3 q11EdgeS005G006082P03LogP2_exact hBridge19
theorem q11EdgeS005G006082P03LogP4_exact : (q11EdgeS005G006082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P03LogP4 := by
  have hBridge1 : q11EdgeS005G006082P03LogP4 = N3.frac (1472456594693401636677288049226270071059810488002426612721071768454119571931216930589100961) (268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841) := by simp only [q11EdgeS005G006082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P03LogP3 = N3.frac (42269963818088189523337664964833397727729062105498984575763867999321) (66414643166098087723497097606567434051062553954083582417164348127738043481) := by simp only [q11EdgeS005G006082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge10 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge9.trans hBridge8
  have hInt11 : (66414643166098087723497097606567434051062553954083582417164348127738043481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42269963818088189523337664964833397727729062105498984575763867999321 : Int) * (34834583749118495432841 : Int) * (268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841 : Int) = (1472456594693401636677288049226270071059810488002426612721071768454119571931216930589100961 : Int) * 66414643166098087723497097606567434051062553954083582417164348127738043481 * 4049685352095495557095561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P03LogP3 * (q11EdgeS005G006082P03LogY ^ 2)) = N3.frac (1472456594693401636677288049226270071059810488002426612721071768454119571931216930589100961) (268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1472456594693401636677288049226270071059810488002426612721071768454119571931216930589100961 : Int) * 268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841 = (1472456594693401636677288049226270071059810488002426612721071768454119571931216930589100961 : Int) * 268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P03LogP3 * (q11EdgeS005G006082P03LogY ^ 2)) = q11EdgeS005G006082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 3 q11EdgeS005G006082P03LogP3 q11EdgeS005G006082P03LogP4 q11EdgeS005G006082P03LogP3_exact hBridge19
theorem q11EdgeS005G006082P03LogP5_exact : (q11EdgeS005G006082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P03LogP5 := by
  have hBridge1 : q11EdgeS005G006082P03LogP5 = N3.frac (51292412564789127672056440167594072509652253019607285627433842274187285368502402064218316517040905760490744060201) (1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801) := by simp only [q11EdgeS005G006082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P03LogP4 = N3.frac (1472456594693401636677288049226270071059810488002426612721071768454119571931216930589100961) (268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841) := by simp only [q11EdgeS005G006082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge10 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge9.trans hBridge8
  have hInt11 : (268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1472456594693401636677288049226270071059810488002426612721071768454119571931216930589100961 : Int) * (34834583749118495432841 : Int) * (1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801 : Int) = (51292412564789127672056440167594072509652253019607285627433842274187285368502402064218316517040905760490744060201 : Int) * 268958407594396632197506652511216113361581674900710139895516566835418076582511684195743089090087841 * 4049685352095495557095561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P03LogP4 * (q11EdgeS005G006082P03LogY ^ 2)) = N3.frac (51292412564789127672056440167594072509652253019607285627433842274187285368502402064218316517040905760490744060201) (1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (51292412564789127672056440167594072509652253019607285627433842274187285368502402064218316517040905760490744060201 : Int) * 1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801 = (51292412564789127672056440167594072509652253019607285627433842274187285368502402064218316517040905760490744060201 : Int) * 1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P03LogP4 * (q11EdgeS005G006082P03LogY ^ 2)) = q11EdgeS005G006082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 4 q11EdgeS005G006082P03LogP4 q11EdgeS005G006082P03LogP5 q11EdgeS005G006082P03LogP4_exact hBridge19
theorem q11EdgeS005G006082P03LogP6_exact : (q11EdgeS005G006082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P03LogP6 := by
  have hBridge1 : q11EdgeS005G006082P03LogP6 = N3.frac (1786749841182484673045227306712254453251700696881665313151357405227293504484430797594922901253199178666638460984988073267536667256461041) (4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361) := by simp only [q11EdgeS005G006082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P03LogP5 = N3.frac (51292412564789127672056440167594072509652253019607285627433842274187285368502402064218316517040905760490744060201) (1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801) := by simp only [q11EdgeS005G006082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge10 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge9.trans hBridge8
  have hInt11 : (1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51292412564789127672056440167594072509652253019607285627433842274187285368502402064218316517040905760490744060201 : Int) * (34834583749118495432841 : Int) * (4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361 : Int) = (1786749841182484673045227306712254453251700696881665313151357405227293504484430797594922901253199178666638460984988073267536667256461041 : Int) * 1089196923557957931657136132455979078348958753110495615387326592126778617563443222050825685200941720465992998891760321173801 * 4049685352095495557095561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P03LogP5 * (q11EdgeS005G006082P03LogY ^ 2)) = N3.frac (1786749841182484673045227306712254453251700696881665313151357405227293504484430797594922901253199178666638460984988073267536667256461041) (4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1786749841182484673045227306712254453251700696881665313151357405227293504484430797594922901253199178666638460984988073267536667256461041 : Int) * 4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361 = (1786749841182484673045227306712254453251700696881665313151357405227293504484430797594922901253199178666638460984988073267536667256461041 : Int) * 4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P03LogP5 * (q11EdgeS005G006082P03LogY ^ 2)) = q11EdgeS005G006082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03LogY ^ 2) 5 q11EdgeS005G006082P03LogP5 q11EdgeS005G006082P03LogP6 q11EdgeS005G006082P03LogP5_exact hBridge19
def q11EdgeS005G006082P03LogPositive : QI := ⟨((34849074965 : Rat) / 68719476736), ((278792599721 : Rat) / 549755813888)⟩
theorem q11EdgeS005G006082P03LogPositive_exact : logPos q11EdgeS005G006082P03LogArgument q11EdgeS005G006082P03LogK = q11EdgeS005G006082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082P03LogArgument q11EdgeS005G006082P03LogK q11EdgeS005G006082P03LogDown q11EdgeS005G006082P03LogUp q11EdgeS005G006082P03LogY q11EdgeS005G006082P03LogH0 q11EdgeS005G006082P03LogP6 q11EdgeS005G006082P03LogPositive
    q11EdgeS005G006082P03LogDown_exact q11EdgeS005G006082P03LogUp_exact q11EdgeS005G006082P03LogY_exact q11EdgeS005G006082P03LogH0_exact q11EdgeS005G006082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P03LogDown = N3.frac (912871375555) (1099511627776) := by simp only [q11EdgeS005G006082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P03LogUp = N3.frac (228217843889) (274877906944) := by simp only [q11EdgeS005G006082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P03LogY = N3.frac (-186640252221) (2012383003331) := by simp only [q11EdgeS005G006082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082P03LogH0 = N3.frac (420549421392741533579860984864475490898490110172677504124120553770622488542140187379550659007722500566092264480327670342903532) (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385) := by simp only [q11EdgeS005G006082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P03LogP6 = N3.frac (1786749841182484673045227306712254453251700696881665313151357405227293504484430797594922901253199178666638460984988073267536667256461041) (4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361) := by simp only [q11EdgeS005G006082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (912871375555 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2012383003331 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-186640252221 : Int) * 1 < (0 : Int) * 2012383003331 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G006082P03LogY) = N3.frac (186640252221) (2012383003331) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-186640252221) (2012383003331))
  have hInt18 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-186640252221 : Int) * (420549421392741533579860984864475490898490110172677504124120553770622488542140187379550659007722500566092264480327670342903532 : Int) * (843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 : Int) = (-78491450080136892926007595261223169124166984070702607232618627845559173841679727159659536054848093092432275522965395885524856769951744572 : Int) * 2012383003331 * 419340815569813803687997410995551945164349119947540811924120737968809767761925640489567888802362562379407304573327723651913385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0) = N3.frac (-78491450080136892926007595261223169124166984070702607232618627845559173841679727159659536054848093092432275522965395885524856769951744572) (843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-78491450080136892926007595261223169124166984070702607232618627845559173841679727159659536054848093092432275522965395885524856769951744572 : Int) * (843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 : Int) = (-156982900160273785852015190522446338248333968141405214465237255691118347683359454319319072109696186184864551045930791771049713539903489144 : Int) * 1 * 843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) = N3.frac (-156982900160273785852015190522446338248333968141405214465237255691118347683359454319319072109696186184864551045930791771049713539903489144) (843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8876429902924259596580363131236385543388656126248461286067708088617580323143277497425046068823669081843850580029638535324031707937983924830468215083784278809491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (186640252221 : Int) * (1786749841182484673045227306712254453251700696881665313151357405227293504484430797594922901253199178666638460984988073267536667256461041 : Int) * (8876429902924259596580363131236385543388656126248461286067708088617580323143277497425046068823669081843850580029638535324031707937983924830468215083784278809491 : Int) = (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061 : Int) * 2012383003331 * 4410904826880139425866059643555198424309035692944664804298699415319356489651572802193050261664215340837380001570439498889077147411038528353846597361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) = N3.frac (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061) (8876429902924259596580363131236385543388656126248461286067708088617580323143277497425046068823669081843850580029638535324031707937983924830468215083784278809491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2012383003331 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-186640252221 : Int) * (-186640252221 : Int) * (4049685352095495557095561 : Int) = (34834583749118495432841 : Int) * 2012383003331 * 2012383003331 := by decide +kernel
  have hBridge37 : (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) = N3.frac (34834583749118495432841) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G006082P03LogY ^ 2) = (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogY) := pow_two q11EdgeS005G006082P03LogY
  have hBridge39 : (q11EdgeS005G006082P03LogY ^ 2) = N3.frac (34834583749118495432841) (4049685352095495557095561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4049685352095495557095561 - (34834583749118495432841 : Int) * 1) * (4049685352095495557095561 : Int) = (4014850768346377061662720 : Int) * 1 * 4049685352095495557095561 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2)) = N3.frac (4014850768346377061662720) (4049685352095495557095561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8876429902924259596580363131236385543388656126248461286067708088617580323143277497425046068823669081843850580029638535324031707937983924830468215083784278809491 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4049685352095495557095561 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (8800076627555199892221167205519230584804322542794287727444420964523212064314870919142666942482621730355818960226836057679203370685055375399901421972427710136320 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4014850768346377061662720 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061 : Int) * 4049685352095495557095561 * (8800076627555199892221167205519230584804322542794287727444420964523212064314870919142666942482621730355818960226836057679203370685055375399901421972427710136320 : Int) = (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061 : Int) * 8876429902924259596580363131236385543388656126248461286067708088617580323143277497425046068823669081843850580029638535324031707937983924830468215083784278809491 * (4014850768346377061662720 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))) = N3.frac (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061) (8800076627555199892221167205519230584804322542794287727444420964523212064314870919142666942482621730355818960226836057679203370685055375399901421972427710136320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8800076627555199892221167205519230584804322542794287727444420964523212064314870919142666942482621730355818960226836057679203370685055375399901421972427710136320 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4400038313777599946110583602759615292402161271397143863722210482261606032157435459571333471241310865177909480113418028839601685342527687699950710986213855068160 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061 : Int) * (4400038313777599946110583602759615292402161271397143863722210482261606032157435459571333471241310865177909480113418028839601685342527687699950710986213855068160 : Int) = (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061 : Int) * 1 * 8800076627555199892221167205519230584804322542794287727444420964523212064314870919142666942482621730355818960226836057679203370685055375399901421972427710136320 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2)))) = N3.frac (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061) (4400038313777599946110583602759615292402161271397143863722210482261606032157435459571333471241310865177909480113418028839601685342527687699950710986213855068160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G006082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G006082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G006082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((228217843889 : Int) * 1099511627776 - (912871375555 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G006082P03LogUp - q11EdgeS005G006082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (912871375555 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (912871375555 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (912871375555 : Int) = (1 : Int) * 1099511627776 * (912871375555 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P03LogUp - q11EdgeS005G006082P03LogDown) / q11EdgeS005G006082P03LogDown) = N3.frac (1) (912871375555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4400038313777599946110583602759615292402161271397143863722210482261606032157435459571333471241310865177909480113418028839601685342527687699950710986213855068160 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (67760590032175039170102987482498075502993283579516015501322041426828732895224506077398535457116187323739805993746637644129865954274926390579240949187693368049664 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-156982900160273785852015190522446338248333968141405214465237255691118347683359454319319072109696186184864551045930791771049713539903489144 : Int) * 4400038313777599946110583602759615292402161271397143863722210482261606032157435459571333471241310865177909480113418028839601685342527687699950710986213855068160 - (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061 : Int) * 843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435) * (67760590032175039170102987482498075502993283579516015501322041426828732895224506077398535457116187323739805993746637644129865954274926390579240949187693368049664 : Int) = (-12605258346519491741532387461930696237057420415114641053427332475964740974931163270904761638384245076522919826741827868243570274689774900396733030118254465609973 : Int) * 843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 * 4400038313777599946110583602759615292402161271397143863722210482261606032157435459571333471241310865177909480113418028839601685342527687699950710986213855068160 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))))) = N3.frac (-12605258346519491741532387461930696237057420415114641053427332475964740974931163270904761638384245076522919826741827868243570274689774900396733030118254465609973) (67760590032175039170102987482498075502993283579516015501322041426828732895224506077398535457116187323739805993746637644129865954274926390579240949187693368049664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G006082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (67760590032175039170102987482498075502993283579516015501322041426828732895224506077398535457116187323739805993746637644129865954274926390579240949187693368049664 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-12605258346519491741532387461930696237057420415114641053427332475964740974931163270904761638384245076522919826741827868243570274689774900396733030118254465609973 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 67760590032175039170102987482498075502993283579516015501322041426828732895224506077398535457116187323739805993746637644129865954274926390579240949187693368049664) * (32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 : Int) = (16385461610489354361276043374417093455749949653910538167836784092845683304631541056451524375455747120970078848400864823358012222308910845488574043278460765031935424484542832519 : Int) * 67760590032175039170102987482498075502993283579516015501322041426828732895224506077398535457116187323739805993746637644129865954274926390579240949187693368049664 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))))) + ((q11EdgeS005G006082P03LogK : Rat) * L2.lo)) = N3.frac (16385461610489354361276043374417093455749949653910538167836784092845683304631541056451524375455747120970078848400864823358012222308910845488574043278460765031935424484542832519) (32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4400038313777599946110583602759615292402161271397143863722210482261606032157435459571333471241310865177909480113418028839601685342527687699950710986213855068160 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-156982900160273785852015190522446338248333968141405214465237255691118347683359454319319072109696186184864551045930791771049713539903489144 : Int) * 4400038313777599946110583602759615292402161271397143863722210482261606032157435459571333471241310865177909480113418028839601685342527687699950710986213855068160 + (333479441014130632264627944665051697426427871663195482237076294460138163510169158630736610478946171689491444836457442089329871188111640784100222061 : Int) * 843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435) * (338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320 : Int) = (-63026291732546102873745761192284728481808684114169535374900530275559195125308955077343242141492091944600841423268957658713036927367117701820695957910520893852471 : Int) * 843874329855652868370113074016181186091851904389838940267556307555133485052152542600292405242515417969428505084992696039563060930978485435 * 4400038313777599946110583602759615292402161271397143863722210482261606032157435459571333471241310865177909480113418028839601685342527687699950710986213855068160 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))))) = N3.frac (-63026291732546102873745761192284728481808684114169535374900530275559195125308955077343242141492091944600841423268957658713036927367117701820695957910520893852471) (338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (912871375555 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-63026291732546102873745761192284728481808684114169535374900530275559195125308955077343242141492091944600841423268957658713036927367117701820695957910520893852471 : Int) * 912871375555 + (1 : Int) * 338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320) * (338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320 : Int) = (-63026291732174963018522573176117997885792399895896255991202131342243974457836282715337379738945250070112134077968020324220855082386505393972687468108492110875447 : Int) * 338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320 * 912871375555 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))))) + ((q11EdgeS005G006082P03LogUp - q11EdgeS005G006082P03LogDown) / q11EdgeS005G006082P03LogDown)) = N3.frac (-63026291732174963018522573176117997885792399895896255991202131342243974457836282715337379738945250070112134077968020324220855082386505393972687468108492110875447) (338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G006082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-63026291732174963018522573176117997885792399895896255991202131342243974457836282715337379738945250070112134077968020324220855082386505393972687468108492110875447 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320) * (32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 : Int) = (16385461610529646690060811200849927937499028129585113940451215231406675592679917506639262042296500470549838229983763912562389904139422157613935200910731086794717922343156654201 : Int) * 338802950160875195850514937412490377514966417897580077506610207134143664476122530386992677285580936618699029968733188220649329771374631952896204745938466840248320 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))))) + ((q11EdgeS005G006082P03LogUp - q11EdgeS005G006082P03LogDown) / q11EdgeS005G006082P03LogDown)) + ((q11EdgeS005G006082P03LogK : Rat) * L2.hi)) = N3.frac (16385461610529646690060811200849927937499028129585113940451215231406675592679917506639262042296500470549838229983763912562389904139422157613935200910731086794717922343156654201) (32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (557585199440 : Int) * 32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 ≤ (16385461610489354361276043374417093455749949653910538167836784092845683304631541056451524375455747120970078848400864823358012222308910845488574043278460765031935424484542832519 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (16385461610489354361276043374417093455749949653910538167836784092845683304631541056451524375455747120970078848400864823358012222308910845488574043278460765031935424484542832519 : Int) * 1099511627776 < ((557585199440 : Int)+1) * 32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))))) + ((q11EdgeS005G006082P03LogK : Rat) * L2.lo))) = N3.frac (557585199440) 1099511627776 := root129_rdn_cert (557585199440 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((557585199442 : Int)-1) * 32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 < (16385461610529646690060811200849927937499028129585113940451215231406675592679917506639262042296500470549838229983763912562389904139422157613935200910731086794717922343156654201 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (16385461610529646690060811200849927937499028129585113940451215231406675592679917506639262042296500470549838229983763912562389904139422157613935200910731086794717922343156654201 : Int) * 1099511627776 ≤ (557585199442 : Int) * 32310767189109344086696141949891126395699159421689994574223538125433317611324551619242923477705091153974440571664160558762486436021292872705097651094290432000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))))) + ((q11EdgeS005G006082P03LogUp - q11EdgeS005G006082P03LogDown) / q11EdgeS005G006082P03LogDown)) + ((q11EdgeS005G006082P03LogK : Rat) * L2.hi))) = N3.frac (557585199442) 1099511627776 := root129_rup_cert (557585199442 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G006082P03LogPositive.lo = N3.frac (34849074965) (68719476736) := by simp only [q11EdgeS005G006082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G006082P03LogPositive.hi = N3.frac (278792599721) (549755813888) := by simp only [q11EdgeS005G006082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (557585199440 : Int) * 68719476736 = (34849074965 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))))) + ((q11EdgeS005G006082P03LogK : Rat) * L2.lo))) = q11EdgeS005G006082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (557585199442 : Int) * 549755813888 = (278792599721 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G006082P03LogY * q11EdgeS005G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G006082P03LogY) * q11EdgeS005G006082P03LogP6) / ((1 : Rat) - (q11EdgeS005G006082P03LogY ^ 2))))) + ((q11EdgeS005G006082P03LogUp - q11EdgeS005G006082P03LogDown) / q11EdgeS005G006082P03LogDown)) + ((q11EdgeS005G006082P03LogK : Rat) * L2.hi))) = q11EdgeS005G006082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G006082P03LogValue : QI := ⟨((34849074965 : Rat) / 68719476736), ((278792599721 : Rat) / 549755813888)⟩
theorem q11EdgeS005G006082P03LogValue_exact : logI q11EdgeS005G006082P03LogArgument = q11EdgeS005G006082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082P03LogArgument q11EdgeS005G006082P03LogK q11EdgeS005G006082P03LogPositive q11EdgeS005G006082P03LogValue q11EdgeS005G006082P03LogK_exact q11EdgeS005G006082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P03LogArgument = N3.frac (9004579564902133225119129386908827110842801) (5422801174383431928652745289921564751562500) := by simp only [q11EdgeS005G006082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5422801174383431928652745289921564751562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 5422801174383431928652745289921564751562500 < (9004579564902133225119129386908827110842801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P03LogPositive.lo = N3.frac (34849074965) (68719476736) := by simp only [q11EdgeS005G006082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082P03LogPositive.hi = N3.frac (278792599721) (549755813888) := by simp only [q11EdgeS005G006082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082P03LogValue.lo = N3.frac (34849074965) (68719476736) := by simp only [q11EdgeS005G006082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082P03LogValue.hi = N3.frac (278792599721) (549755813888) := by simp only [q11EdgeS005G006082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34849074965 : Int) * 68719476736 = (34849074965 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P03LogPositive.lo = q11EdgeS005G006082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (278792599721 : Int) * 549755813888 = (278792599721 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082P03LogPositive.hi = q11EdgeS005G006082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082P03AtanMagnitude : Rat := ((1390548836517061558599 : Rat) / 2659126453962500000000)
def q11EdgeS005G006082P03AtanReduced : Rat := ((1390548836517061558599 : Rat) / 2659126453962500000000)
def q11EdgeS005G006082P03AtanRatio : Rat := ((121971219071623117198 : Rat) / 6708801744442061558599)
def q11EdgeS005G006082P03AtanDown : Rat := ((19989974175 : Rat) / 1099511627776)
def q11EdgeS005G006082P03AtanUp : Rat := ((624686693 : Rat) / 34359738368)
def q11EdgeS005G006082P03AtanIndex : Nat := 2
theorem q11EdgeS005G006082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082P03AtanArgument = q11EdgeS005G006082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082P03AtanArgument = N3.frac (1390548836517061558599) (2659126453962500000000) := by simp only [q11EdgeS005G006082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2659126453962500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2659126453962500000000 ≤ (1390548836517061558599 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P03AtanMagnitude = N3.frac (1390548836517061558599) (2659126453962500000000) := by simp only [q11EdgeS005G006082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1390548836517061558599 : Int) * 2659126453962500000000 = (1390548836517061558599 : Int) * 2659126453962500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P03AtanArgument = q11EdgeS005G006082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082P03AtanMagnitude = q11EdgeS005G006082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G006082P03AtanMagnitude = N3.frac (1390548836517061558599) (2659126453962500000000) := by simp only [q11EdgeS005G006082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2659126453962500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1390548836517061558599 : Int) * 1 ≤ (1 : Int) * 2659126453962500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P03AtanReduced = N3.frac (1390548836517061558599) (2659126453962500000000) := by simp only [q11EdgeS005G006082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1390548836517061558599 : Int) * 2659126453962500000000 = (1390548836517061558599 : Int) * 2659126453962500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P03AtanMagnitude = q11EdgeS005G006082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P03AtanIndex_exact : atIdx q11EdgeS005G006082P03AtanReduced = q11EdgeS005G006082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G006082P03AtanReduced = N3.frac (1390548836517061558599) (2659126453962500000000) := by simp only [q11EdgeS005G006082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2659126453962500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2659126453962500000000 ≤ (1390548836517061558599 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2659126453962500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2659126453962500000000 ≤ (1390548836517061558599 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2659126453962500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1390548836517061558599 : Int) * 8 < (5 : Int) * 2659126453962500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G006082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G006082P03AtanIndex]
theorem q11EdgeS005G006082P03AtanRatio_exact : (q11EdgeS005G006082P03AtanReduced - (q11EdgeS005G006082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082P03AtanReduced * ((q11EdgeS005G006082P03AtanIndex : Rat) / 4)) = q11EdgeS005G006082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G006082P03AtanReduced = N3.frac (1390548836517061558599) (2659126453962500000000) := by simp only [q11EdgeS005G006082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G006082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G006082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G006082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1390548836517061558599 : Int) * 2 - (1 : Int) * 2659126453962500000000) * (2659126453962500000000 : Int) = (60985609535811558599 : Int) * 2659126453962500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082P03AtanReduced - ((q11EdgeS005G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (60985609535811558599) (2659126453962500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1390548836517061558599 : Int) * (1 : Int) * (5318252907925000000000 : Int) = (1390548836517061558599 : Int) * 2659126453962500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P03AtanReduced * ((q11EdgeS005G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1390548836517061558599) (5318252907925000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 5318252907925000000000 + (1390548836517061558599 : Int) * 1) * (5318252907925000000000 : Int) = (6708801744442061558599 : Int) * 1 * 5318252907925000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082P03AtanReduced * ((q11EdgeS005G006082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6708801744442061558599) (5318252907925000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2659126453962500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5318252907925000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6708801744442061558599 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6708801744442061558599 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (60985609535811558599 : Int) * 5318252907925000000000 * (6708801744442061558599 : Int) = (121971219071623117198 : Int) * 2659126453962500000000 * (6708801744442061558599 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082P03AtanReduced - ((q11EdgeS005G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P03AtanReduced * ((q11EdgeS005G006082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (121971219071623117198) (6708801744442061558599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082P03AtanRatio = N3.frac (121971219071623117198) (6708801744442061558599) := by simp only [q11EdgeS005G006082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6708801744442061558599 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6708801744442061558599 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (121971219071623117198 : Int) * 6708801744442061558599 = (121971219071623117198 : Int) * 6708801744442061558599 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082P03AtanReduced - ((q11EdgeS005G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P03AtanReduced * ((q11EdgeS005G006082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082P03AtanDown_exact : rdn q11EdgeS005G006082P03AtanRatio = q11EdgeS005G006082P03AtanDown := by
  have hBridge1 : q11EdgeS005G006082P03AtanRatio = N3.frac (121971219071623117198) (6708801744442061558599) := by simp only [q11EdgeS005G006082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6708801744442061558599 : Nat) := by decide +kernel
  have hInt3 : (19989974175 : Int) * 6708801744442061558599 ≤ (121971219071623117198 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (121971219071623117198 : Int) * 1099511627776 < ((19989974175 : Int)+1) * 6708801744442061558599 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082P03AtanRatio) = N3.frac (19989974175) 1099511627776 := root129_rdn_cert (19989974175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19989974175 : Int) * 1099511627776 = (19989974175 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082P03AtanRatio) = q11EdgeS005G006082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082P03AtanUp_exact : rup q11EdgeS005G006082P03AtanRatio = q11EdgeS005G006082P03AtanUp := by
  have hBridge1 : q11EdgeS005G006082P03AtanRatio = N3.frac (121971219071623117198) (6708801744442061558599) := by simp only [q11EdgeS005G006082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6708801744442061558599 : Nat) := by decide +kernel
  have hInt3 : ((19989974176 : Int)-1) * 6708801744442061558599 < (121971219071623117198 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (121971219071623117198 : Int) * 1099511627776 ≤ (19989974176 : Int) * 6708801744442061558599 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082P03AtanRatio) = N3.frac (19989974176) 1099511627776 := root129_rup_cert (19989974176 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P03AtanUp = N3.frac (624686693) (34359738368) := by simp only [q11EdgeS005G006082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19989974176 : Int) * 34359738368 = (624686693 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082P03AtanRatio) = q11EdgeS005G006082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082P03AtanH0 : Rat := ((198811337470141549266816022718970458414810640927247472148045296871358518976816525532191320343291660972654353680663594395577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G006082P03AtanH1 : Rat := ((164438390858891350193902426489462272022322976744316158228541369062799083891995743289936811273971477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G006082P03AtanH2 : Rat := ((136015111435518941849823706490819920154870883947132971177012005003938350877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G006082P03AtanH3 : Rat := ((16072386062448436723461433117808134116526017087111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G006082P03AtanH4 : Rat := ((13294587624153266419392311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G006082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P03AtanP1 : Rat := ((399599067517166930625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G006082P03AtanP2 : Rat := ((159679414760589335189469087882083562890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G006082P03AtanP3 : Rat := ((63807745240018439527592421439068628750425111196783683837890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G006082P03AtanP4 : Rat := ((25497515498284315253904142652209768989293818477190997384009011140569189605712890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G006082P03AtanP5 : Rat := ((10188783417118924305005030284699402179822815954186275923584221260334398764298567167453236484527587890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G006082P03AtanP6 : Rat := ((4071428352615095826957926695493788324038123206716950636639615050450578612107670419588228878424774767779645979404449462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G006082P03AtanH6_exact : hsum (-q11EdgeS005G006082P03AtanDown ^ 2) 6 0 = q11EdgeS005G006082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge8 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (-399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082P03AtanH5_exact : hsum (-q11EdgeS005G006082P03AtanDown ^ 2) 5 1 = q11EdgeS005G006082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge8 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (-399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-399599067517166930625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH6)) = q11EdgeS005G006082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P03AtanDown ^ 2) 5 0 q11EdgeS005G006082P03AtanH6 q11EdgeS005G006082P03AtanH5 q11EdgeS005G006082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0fa243567e21c7e6 : q11EdgeS005G006082P03AtanH4 = N3.frac (13294587624153266419392311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanH4_exact : hsum (-q11EdgeS005G006082P03AtanDown ^ 2) 4 2 = q11EdgeS005G006082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge8 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (-399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P03AtanH4 = N3.frac (13294587624153266419392311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fa243567e21c7e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-399599067517166930625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-399599067517166930625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH5) = N3.frac (-399599067517166930625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-399599067517166930625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294587624153266419392311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH5)) = N3.frac (13294587624153266419392311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294587624153266419392311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294587624153266419392311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH5)) = q11EdgeS005G006082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P03AtanDown ^ 2) 4 1 q11EdgeS005G006082P03AtanH5 q11EdgeS005G006082P03AtanH4 q11EdgeS005G006082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4fcf33078b5fc84 : q11EdgeS005G006082P03AtanH3 = N3.frac (16072386062448436723461433117808134116526017087111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanH3_exact : hsum (-q11EdgeS005G006082P03AtanDown ^ 2) 3 3 = q11EdgeS005G006082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge8 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (-399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P03AtanH3 = N3.frac (16072386062448436723461433117808134116526017087111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4fcf33078b5fc84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P03AtanH4 = N3.frac (13294587624153266419392311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fa243567e21c7e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-399599067517166930625 : Int) * (13294587624153266419392311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-590278313070768111300006010139871384177269375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH4) = N3.frac (-590278313070768111300006010139871384177269375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-590278313070768111300006010139871384177269375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072386062448436723461433117808134116526017087111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH4)) = N3.frac (16072386062448436723461433117808134116526017087111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072386062448436723461433117808134116526017087111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072386062448436723461433117808134116526017087111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH4)) = q11EdgeS005G006082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P03AtanDown ^ 2) 3 2 q11EdgeS005G006082P03AtanH4 q11EdgeS005G006082P03AtanH3 q11EdgeS005G006082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5bbb59495eea747c : q11EdgeS005G006082P03AtanH2 = N3.frac (136015111435518941849823706490819920154870883947132971177012005003938350877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanH2_exact : hsum (-q11EdgeS005G006082P03AtanDown ^ 2) 2 4 = q11EdgeS005G006082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge8 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (-399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P03AtanH2 = N3.frac (136015111435518941849823706490819920154870883947132971177012005003938350877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5bbb59495eea747c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P03AtanH3 = N3.frac (16072386062448436723461433117808134116526017087111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4fcf33078b5fc84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-399599067517166930625 : Int) * (16072386062448436723461433117808134116526017087111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-6422510483330305618040213276961112769075222457937719670334499118674375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH3) = N3.frac (-6422510483330305618040213276961112769075222457937719670334499118674375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-6422510483330305618040213276961112769075222457937719670334499118674375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136015111435518941849823706490819920154870883947132971177012005003938350877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH3)) = N3.frac (136015111435518941849823706490819920154870883947132971177012005003938350877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136015111435518941849823706490819920154870883947132971177012005003938350877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136015111435518941849823706490819920154870883947132971177012005003938350877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH3)) = q11EdgeS005G006082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P03AtanDown ^ 2) 2 3 q11EdgeS005G006082P03AtanH3 q11EdgeS005G006082P03AtanH2 q11EdgeS005G006082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_02d7b277a47c918d : q11EdgeS005G006082P03AtanH1 = N3.frac (164438390858891350193902426489462272022322976744316158228541369062799083891995743289936811273971477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanH1_exact : hsum (-q11EdgeS005G006082P03AtanDown ^ 2) 1 5 = q11EdgeS005G006082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge8 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (-399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P03AtanH1 = N3.frac (164438390858891350193902426489462272022322976744316158228541369062799083891995743289936811273971477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02d7b277a47c918d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P03AtanH2 = N3.frac (136015111435518941849823706490819920154870883947132971177012005003938350877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5bbb59495eea747c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-399599067517166930625 : Int) * (136015111435518941849823706490819920154870883947132971177012005003938350877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-10870302339575383504748295197746934028423825715368352460278246503944997704526353943756473381625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH2) = N3.frac (-10870302339575383504748295197746934028423825715368352460278246503944997704526353943756473381625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-10870302339575383504748295197746934028423825715368352460278246503944997704526353943756473381625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164438390858891350193902426489462272022322976744316158228541369062799083891995743289936811273971477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH2)) = N3.frac (164438390858891350193902426489462272022322976744316158228541369062799083891995743289936811273971477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164438390858891350193902426489462272022322976744316158228541369062799083891995743289936811273971477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164438390858891350193902426489462272022322976744316158228541369062799083891995743289936811273971477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH2)) = q11EdgeS005G006082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P03AtanDown ^ 2) 1 4 q11EdgeS005G006082P03AtanH2 q11EdgeS005G006082P03AtanH1 q11EdgeS005G006082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a2dba6ec78de893f : q11EdgeS005G006082P03AtanH0 = N3.frac (198811337470141549266816022718970458414810640927247472148045296871358518976816525532191320343291660972654353680663594395577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanH0_exact : hsum (-q11EdgeS005G006082P03AtanDown ^ 2) 0 6 = q11EdgeS005G006082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge8 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (-399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P03AtanH0 = N3.frac (198811337470141549266816022718970458414810640927247472148045296871358518976816525532191320343291660972654353680663594395577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2dba6ec78de893f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P03AtanH1 = N3.frac (164438390858891350193902426489462272022322976744316158228541369062799083891995743289936811273971477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02d7b277a47c918d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-399599067517166930625 : Int) * (164438390858891350193902426489462272022322976744316158228541369062799083891995743289936811273971477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-21903142550412136689753525261455908576705120602738339915473582271347918480246454291371859278952047910190561237962594375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH1) = N3.frac (-21903142550412136689753525261455908576705120602738339915473582271347918480246454291371859278952047910190561237962594375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-21903142550412136689753525261455908576705120602738339915473582271347918480246454291371859278952047910190561237962594375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198811337470141549266816022718970458414810640927247472148045296871358518976816525532191320343291660972654353680663594395577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH1)) = N3.frac (198811337470141549266816022718970458414810640927247472148045296871358518976816525532191320343291660972654353680663594395577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198811337470141549266816022718970458414810640927247472148045296871358518976816525532191320343291660972654353680663594395577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198811337470141549266816022718970458414810640927247472148045296871358518976816525532191320343291660972654353680663594395577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P03AtanDown ^ 2)) * q11EdgeS005G006082P03AtanH1)) = q11EdgeS005G006082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P03AtanDown ^ 2) 0 5 q11EdgeS005G006082P03AtanH1 q11EdgeS005G006082P03AtanH0 q11EdgeS005G006082P03AtanH1_exact hBridge33
theorem q11EdgeS005G006082P03AtanP0_exact : (q11EdgeS005G006082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G006082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f0e470763a2ba37c : q11EdgeS005G006082P03AtanP1 = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanP1_exact : (q11EdgeS005G006082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G006082P03AtanP1 = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0e470763a2ba37c
  have hBridge2 : q11EdgeS005G006082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge10 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (399599067517166930625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P03AtanP0 * (q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (399599067517166930625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (399599067517166930625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P03AtanP0 * (q11EdgeS005G006082P03AtanDown ^ 2)) = q11EdgeS005G006082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03AtanDown ^ 2) 0 q11EdgeS005G006082P03AtanP0 q11EdgeS005G006082P03AtanP1 q11EdgeS005G006082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7582b283319d55b8 : q11EdgeS005G006082P03AtanP2 = N3.frac (159679414760589335189469087882083562890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanP2_exact : (q11EdgeS005G006082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G006082P03AtanP2 = N3.frac (159679414760589335189469087882083562890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7582b283319d55b8
  have hBridge2 : q11EdgeS005G006082P03AtanP1 = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0e470763a2ba37c
  have hBridge3 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge10 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (399599067517166930625 : Int) * (399599067517166930625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (159679414760589335189469087882083562890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P03AtanP1 * (q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (159679414760589335189469087882083562890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159679414760589335189469087882083562890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (159679414760589335189469087882083562890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P03AtanP1 * (q11EdgeS005G006082P03AtanDown ^ 2)) = q11EdgeS005G006082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03AtanDown ^ 2) 1 q11EdgeS005G006082P03AtanP1 q11EdgeS005G006082P03AtanP2 q11EdgeS005G006082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_855f77a18ed49487 : q11EdgeS005G006082P03AtanP3 = N3.frac (63807745240018439527592421439068628750425111196783683837890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanP3_exact : (q11EdgeS005G006082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G006082P03AtanP3 = N3.frac (63807745240018439527592421439068628750425111196783683837890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_855f77a18ed49487
  have hBridge2 : q11EdgeS005G006082P03AtanP2 = N3.frac (159679414760589335189469087882083562890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7582b283319d55b8
  have hBridge3 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge10 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159679414760589335189469087882083562890625 : Int) * (399599067517166930625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (63807745240018439527592421439068628750425111196783683837890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P03AtanP2 * (q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (63807745240018439527592421439068628750425111196783683837890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63807745240018439527592421439068628750425111196783683837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (63807745240018439527592421439068628750425111196783683837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P03AtanP2 * (q11EdgeS005G006082P03AtanDown ^ 2)) = q11EdgeS005G006082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03AtanDown ^ 2) 2 q11EdgeS005G006082P03AtanP2 q11EdgeS005G006082P03AtanP3 q11EdgeS005G006082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_811a04be41b94f2a : q11EdgeS005G006082P03AtanP4 = N3.frac (25497515498284315253904142652209768989293818477190997384009011140569189605712890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanP4_exact : (q11EdgeS005G006082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G006082P03AtanP4 = N3.frac (25497515498284315253904142652209768989293818477190997384009011140569189605712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_811a04be41b94f2a
  have hBridge2 : q11EdgeS005G006082P03AtanP3 = N3.frac (63807745240018439527592421439068628750425111196783683837890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_855f77a18ed49487
  have hBridge3 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge10 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63807745240018439527592421439068628750425111196783683837890625 : Int) * (399599067517166930625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25497515498284315253904142652209768989293818477190997384009011140569189605712890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P03AtanP3 * (q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (25497515498284315253904142652209768989293818477190997384009011140569189605712890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25497515498284315253904142652209768989293818477190997384009011140569189605712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25497515498284315253904142652209768989293818477190997384009011140569189605712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P03AtanP3 * (q11EdgeS005G006082P03AtanDown ^ 2)) = q11EdgeS005G006082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03AtanDown ^ 2) 3 q11EdgeS005G006082P03AtanP3 q11EdgeS005G006082P03AtanP4 q11EdgeS005G006082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0fb3b2641a2e3198 : q11EdgeS005G006082P03AtanP5 = N3.frac (10188783417118924305005030284699402179822815954186275923584221260334398764298567167453236484527587890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanP5_exact : (q11EdgeS005G006082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G006082P03AtanP5 = N3.frac (10188783417118924305005030284699402179822815954186275923584221260334398764298567167453236484527587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0fb3b2641a2e3198
  have hBridge2 : q11EdgeS005G006082P03AtanP4 = N3.frac (25497515498284315253904142652209768989293818477190997384009011140569189605712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_811a04be41b94f2a
  have hBridge3 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge10 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25497515498284315253904142652209768989293818477190997384009011140569189605712890625 : Int) * (399599067517166930625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10188783417118924305005030284699402179822815954186275923584221260334398764298567167453236484527587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P03AtanP4 * (q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (10188783417118924305005030284699402179822815954186275923584221260334398764298567167453236484527587890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10188783417118924305005030284699402179822815954186275923584221260334398764298567167453236484527587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10188783417118924305005030284699402179822815954186275923584221260334398764298567167453236484527587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P03AtanP4 * (q11EdgeS005G006082P03AtanDown ^ 2)) = q11EdgeS005G006082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03AtanDown ^ 2) 4 q11EdgeS005G006082P03AtanP4 q11EdgeS005G006082P03AtanP5 q11EdgeS005G006082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1ac44e67527e0b32 : q11EdgeS005G006082P03AtanP6 = N3.frac (4071428352615095826957926695493788324038123206716950636639615050450578612107670419588228878424774767779645979404449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanP6_exact : (q11EdgeS005G006082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G006082P03AtanP6 = N3.frac (4071428352615095826957926695493788324038123206716950636639615050450578612107670419588228878424774767779645979404449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ac44e67527e0b32
  have hBridge2 : q11EdgeS005G006082P03AtanP5 = N3.frac (10188783417118924305005030284699402179822815954186275923584221260334398764298567167453236484527587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0fb3b2641a2e3198
  have hBridge3 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19989974175 : Int) * (19989974175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (399599067517166930625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P03AtanDown ^ 2) = (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanDown) := pow_two q11EdgeS005G006082P03AtanDown
  have hBridge10 : (q11EdgeS005G006082P03AtanDown ^ 2) = N3.frac (399599067517166930625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10188783417118924305005030284699402179822815954186275923584221260334398764298567167453236484527587890625 : Int) * (399599067517166930625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4071428352615095826957926695493788324038123206716950636639615050450578612107670419588228878424774767779645979404449462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P03AtanP5 * (q11EdgeS005G006082P03AtanDown ^ 2)) = N3.frac (4071428352615095826957926695493788324038123206716950636639615050450578612107670419588228878424774767779645979404449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4071428352615095826957926695493788324038123206716950636639615050450578612107670419588228878424774767779645979404449462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4071428352615095826957926695493788324038123206716950636639615050450578612107670419588228878424774767779645979404449462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P03AtanP5 * (q11EdgeS005G006082P03AtanDown ^ 2)) = q11EdgeS005G006082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P03AtanDown ^ 2) 5 q11EdgeS005G006082P03AtanP5 q11EdgeS005G006082P03AtanP6 q11EdgeS005G006082P03AtanP5_exact hBridge19
def q11EdgeS005G006082P03AtanSeries : QI := ⟨((62459195414371908211917350943372336193375257174847598991702887984497746791901909055454507275300139220842567047612534510990048264127761637836338105840067082925 : Rat) / (1001 * 2 ^ 520)), ((62459195417496778510796192880119432358529806687313933175800971653158894873070127225913721712880320939806197447593231140234944732409821440594370216480003392851 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G006082P03AtanShifted : QI := ⟨((789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857 : Rat) / (477313995361328125 * 2 ^ 520)), ((157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G006082P03AtanPositive : QI := ⟨((789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857 : Rat) / (477313995361328125 * 2 ^ 520)), ((157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G006082P03AtanValue : QI := ⟨((529773709399 : Rat) / 1099511627776), ((529773709401 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_94499ac817cb4ab9 : q11EdgeS005G006082P03AtanSeries.lo = N3.frac (62459195414371908211917350943372336193375257174847598991702887984497746791901909055454507275300139220842567047612534510990048264127761637836338105840067082925) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45e919b586269280 : q11EdgeS005G006082P03AtanSeries.hi = N3.frac (62459195417496778510796192880119432358529806687313933175800971653158894873070127225913721712880320939806197447593231140234944732409821440594370216480003392851) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanSeries_exact : atser q11EdgeS005G006082P03AtanRatio = q11EdgeS005G006082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082P03AtanRatio q11EdgeS005G006082P03AtanDown q11EdgeS005G006082P03AtanUp q11EdgeS005G006082P03AtanH0 q11EdgeS005G006082P03AtanP6 q11EdgeS005G006082P03AtanSeries
    q11EdgeS005G006082P03AtanDown_exact q11EdgeS005G006082P03AtanUp_exact q11EdgeS005G006082P03AtanH0_exact q11EdgeS005G006082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P03AtanDown = N3.frac (19989974175) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P03AtanUp = N3.frac (624686693) (34359738368) := by simp only [q11EdgeS005G006082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P03AtanH0 = N3.frac (198811337470141549266816022718970458414810640927247472148045296871358518976816525532191320343291660972654353680663594395577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2dba6ec78de893f
  have hBridge7 : q11EdgeS005G006082P03AtanP6 = N3.frac (4071428352615095826957926695493788324038123206716950636639615050450578612107670419588228878424774767779645979404449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ac44e67527e0b32
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19989974175 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G006082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (19989974175 : Int) * (198811337470141549266816022718970458414810640927247472148045296871358518976816525532191320343291660972654353680663594395577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (3974233501725339403438142478628432746299976149650875022073457261188665091512809769101732624821552437336215911277781448830258964223975 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanH0) = N3.frac (3974233501725339403438142478628432746299976149650875022073457261188665091512809769101732624821552437336215911277781448830258964223975) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19989974175 : Int) * (4071428352615095826957926695493788324038123206716950636639615050450578612107670419588228878424774767779645979404449462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (81387747624138559296039223454463917470438614617740029761175713640448388569839674006980109413700462288106745218937526643276214599609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanP6) = N3.frac (81387747624138559296039223454463917470438614617740029761175713640448388569839674006980109413700462288106745218937526643276214599609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (81387747624138559296039223454463917470438614617740029761175713640448388569839674006980109413700462288106745218937526643276214599609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (81387747624138559296039223454463917470438614617740029761175713640448388569839674006980109413700462288106745218937526643276214599609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanP6) / (13 : Rat)) = N3.frac (81387747624138559296039223454463917470438614617740029761175713640448388569839674006980109413700462288106745218937526643276214599609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3974233501725339403438142478628432746299976149650875022073457261188665091512809769101732624821552437336215911277781448830258964223975 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (81387747624138559296039223454463917470438614617740029761175713640448388569839674006980109413700462288106745218937526643276214599609375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (62459195414371908211917350943372336193375257174847598991702887984497746791901909055454507275300139220842567047612534510990048264127761637836338105840067082925 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanH0) - ((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanP6) / (13 : Rat))) = N3.frac (62459195414371908211917350943372336193375257174847598991702887984497746791901909055454507275300139220842567047612534510990048264127761637836338105840067082925) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3974233501725339403438142478628432746299976149650875022073457261188665091512809769101732624821552437336215911277781448830258964223975 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (81387747624138559296039223454463917470438614617740029761175713640448388569839674006980109413700462288106745218937526643276214599609375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (62459195414371908211929884656506453531506847215259586434993335531148878756485130115355136327139894530639641984462244382182416702891478016939402642888406926675 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanH0) + ((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanP6) / (13 : Rat))) = N3.frac (62459195414371908211929884656506453531506847215259586434993335531148878756485130115355136327139894530639641984462244382182416702891478016939402642888406926675) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((624686693 : Int) * 1099511627776 - (19989974175 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G006082P03AtanUp - q11EdgeS005G006082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((62459195414371908211929884656506453531506847215259586434993335531148878756485130115355136327139894530639641984462244382182416702891478016939402642888406926675 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (62459195417496778510796192880119432358529806687313933175800971653158894873070127225913721712880320939806197447593231140234944732409821440594370216480003392851 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanH0) + ((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P03AtanUp - q11EdgeS005G006082P03AtanDown)) = N3.frac (62459195417496778510796192880119432358529806687313933175800971653158894873070127225913721712880320939806197447593231140234944732409821440594370216480003392851) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G006082P03AtanSeries.lo = N3.frac (62459195414371908211917350943372336193375257174847598991702887984497746791901909055454507275300139220842567047612534510990048264127761637836338105840067082925) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94499ac817cb4ab9
  have hBridge52 : q11EdgeS005G006082P03AtanSeries.hi = N3.frac (62459195417496778510796192880119432358529806687313933175800971653158894873070127225913721712880320939806197447593231140234944732409821440594370216480003392851) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e919b586269280
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (62459195414371908211917350943372336193375257174847598991702887984497746791901909055454507275300139220842567047612534510990048264127761637836338105840067082925 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (62459195414371908211917350943372336193375257174847598991702887984497746791901909055454507275300139220842567047612534510990048264127761637836338105840067082925 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanH0) - ((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanP6) / (13 : Rat))) = q11EdgeS005G006082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (62459195417496778510796192880119432358529806687313933175800971653158894873070127225913721712880320939806197447593231140234944732409821440594370216480003392851 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (62459195417496778510796192880119432358529806687313933175800971653158894873070127225913721712880320939806197447593231140234944732409821440594370216480003392851 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanH0) + ((q11EdgeS005G006082P03AtanDown * q11EdgeS005G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P03AtanUp - q11EdgeS005G006082P03AtanDown)) = q11EdgeS005G006082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fceec38a2e15bc6e : q11EdgeS005G006082P03AtanShifted.lo = N3.frac (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afdd9f0db75be061 : q11EdgeS005G006082P03AtanShifted.hi = N3.frac (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanShifted_exact : atanS q11EdgeS005G006082P03AtanReduced = q11EdgeS005G006082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082P03AtanReduced q11EdgeS005G006082P03AtanRatio q11EdgeS005G006082P03AtanIndex q11EdgeS005G006082P03AtanSeries q11EdgeS005G006082P03AtanShifted
    q11EdgeS005G006082P03AtanIndex_exact q11EdgeS005G006082P03AtanRatio_exact q11EdgeS005G006082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P03AtanSeries.lo = N3.frac (62459195414371908211917350943372336193375257174847598991702887984497746791901909055454507275300139220842567047612534510990048264127761637836338105840067082925) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94499ac817cb4ab9
  have hBridge9 : q11EdgeS005G006082P03AtanSeries.hi = N3.frac (62459195417496778510796192880119432358529806687313933175800971653158894873070127225913721712880320939806197447593231140234944732409821440594370216480003392851) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e919b586269280
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (62459195414371908211917350943372336193375257174847598991702887984497746791901909055454507275300139220842567047612534510990048264127761637836338105840067082925 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G006082P03AtanSeries.lo) = N3.frac (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (62459195417496778510796192880119432358529806687313933175800971653158894873070127225913721712880320939806197447593231140234944732409821440594370216480003392851 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G006082P03AtanSeries.hi) = N3.frac (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082P03AtanShifted.lo = N3.frac (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fceec38a2e15bc6e
  have hBridge21 : q11EdgeS005G006082P03AtanShifted.hi = N3.frac (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afdd9f0db75be061
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G006082P03AtanSeries.lo) = q11EdgeS005G006082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G006082P03AtanSeries.hi) = q11EdgeS005G006082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_765fe3a3c1ff07aa : q11EdgeS005G006082P03AtanPositive.lo = N3.frac (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f713a9348483f6b : q11EdgeS005G006082P03AtanPositive.hi = N3.frac (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P03AtanPositive_exact : atanP q11EdgeS005G006082P03AtanMagnitude = q11EdgeS005G006082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082P03AtanMagnitude q11EdgeS005G006082P03AtanReduced q11EdgeS005G006082P03AtanShifted q11EdgeS005G006082P03AtanPositive
    q11EdgeS005G006082P03AtanReduced_exact q11EdgeS005G006082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P03AtanMagnitude = N3.frac (1390548836517061558599) (2659126453962500000000) := by simp only [q11EdgeS005G006082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2659126453962500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1390548836517061558599 : Int) * 1 ≤ (1 : Int) * 2659126453962500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P03AtanShifted.lo = N3.frac (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fceec38a2e15bc6e
  have hBridge10 : q11EdgeS005G006082P03AtanShifted.hi = N3.frac (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afdd9f0db75be061
  have hBridge11 : q11EdgeS005G006082P03AtanPositive.lo = N3.frac (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_765fe3a3c1ff07aa
  have hBridge12 : q11EdgeS005G006082P03AtanPositive.hi = N3.frac (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f713a9348483f6b
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082P03AtanShifted.lo = q11EdgeS005G006082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082P03AtanShifted.hi = q11EdgeS005G006082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082P03AtanValue_exact : atanI q11EdgeS005G006082P03AtanArgument = q11EdgeS005G006082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082P03AtanArgument q11EdgeS005G006082P03AtanMagnitude q11EdgeS005G006082P03AtanPositive q11EdgeS005G006082P03AtanValue
    q11EdgeS005G006082P03AtanMagnitude_exact q11EdgeS005G006082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P03AtanArgument = N3.frac (1390548836517061558599) (2659126453962500000000) := by simp only [q11EdgeS005G006082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2659126453962500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2659126453962500000000 ≤ (1390548836517061558599 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P03AtanPositive.lo = N3.frac (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_765fe3a3c1ff07aa
  have hBridge10 : q11EdgeS005G006082P03AtanPositive.hi = N3.frac (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f713a9348483f6b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (529773709399 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 443454538953762257132756351215031831426925726602304798850612921180621576669435884366523829783955292549163442426597738766573561908883539861047427465115347147154686316518572032 rfl
  have hInt13 : (789391579447751843651244216402672074581085976999415496929886090819361633257370087670043165978169412509895737660946549342730493601652079528839440502096085999118713388404243857 : Int) * 1099511627776 < ((529773709399 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1194877460298256748808845092047181544257503617442249128285774408551493388431103730352552851425159738104855342979246076773539674992332099362143500593367340852845313683481427967 rfl
  have hBridge14 : (rdn q11EdgeS005G006082P03AtanPositive.lo) = N3.frac (529773709399) 1099511627776 := root129_rdn_cert (529773709399 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((529773709401 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88690908152339723171902458773341305802382587112318737671465803304314382199279331199669840984517601551244406115426107081357332256680725917933469012118871325114619584822902783 rfl
  have hInt17 : (157878315889848379585190657051366711891114865274303892107662764660872341189148935435217661325294556461048492195821870086785981501562629495646505545948563140428352481944889059 : Int) * 1099511627776 ≤ (529773709401 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 238975491698064078016417829879101369334503281696592047755811662642108610820828591744145495257305404579559350965742656026665315123562401926704716599577666274885380415177097216 rfl
  have hBridge18 : (rup q11EdgeS005G006082P03AtanPositive.hi) = N3.frac (529773709401) 1099511627776 := root129_rup_cert (529773709401 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082P03AtanValue.lo = N3.frac (529773709399) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082P03AtanValue.hi = N3.frac (529773709401) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (529773709399 : Int) * 1099511627776 = (529773709399 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082P03AtanPositive.lo) = q11EdgeS005G006082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (529773709401 : Int) * 1099511627776 = (529773709401 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082P03AtanPositive.hi) = q11EdgeS005G006082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082P03 : EV := ⟨⟨((57432568443 : Rat) / 549755813888), ((57432568445 : Rat) / 549755813888)⟩, ⟨((34849074965 : Rat) / 137438953472), ((278792599721 : Rat) / 1099511627776)⟩, ⟨((529773709399 : Rat) / 1099511627776), ((529773709401 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G006082P03AtU_exact : edge q11EdgeS005G006082P03U q11EdgeS005G006082Y = q11EdgeS005G006082P03 := by
  refine q11Edge082_exact q11EdgeS005G006082P03U q11EdgeS005G006082Y q11EdgeS005G006082P03LogArgument q11EdgeS005G006082P03AtanArgument q11EdgeS005G006082P03LogValue q11EdgeS005G006082P03AtanValue q11EdgeS005G006082P03
    q11EdgeS005G006082P03LogArgument_exact q11EdgeS005G006082P03AtanArgument_exact q11EdgeS005G006082P03LogValue_exact q11EdgeS005G006082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P03U = N3.frac (1390548836517061558599) (2328690871366019661250) := by simp only [q11EdgeS005G006082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (2328690871366019661250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 2328690871366019661250 ≤ (1390548836517061558599 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082P03LogValue.lo = N3.frac (34849074965) (68719476736) := by simp only [q11EdgeS005G006082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082P03LogValue.hi = N3.frac (278792599721) (549755813888) := by simp only [q11EdgeS005G006082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (34849074965 : Int) * (137438953472 : Int) = (34849074965 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.lo) = N3.frac (34849074965) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (278792599721 : Int) * (1099511627776 : Int) = (278792599721 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.hi) = N3.frac (278792599721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082P03AtanValue.lo = N3.frac (529773709399) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082P03AtanValue.hi = N3.frac (529773709401) (1099511627776) := by simp only [q11EdgeS005G006082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((34849074965 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-102589878507 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.lo) - (1 : Rat)) = N3.frac (-102589878507) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2328690871366019661250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (320052836320345513304375951360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1390548836517061558599 : Int) * (-102589878507 : Int) * (320052836320345513304375951360000 : Int) = (-142656236196335550329311471131693 : Int) * 2328690871366019661250 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.lo) - (1 : Rat))) = N3.frac (-142656236196335550329311471131693) (320052836320345513304375951360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (529773709399 : Int) * (16002641816017275665218797568 : Int) = (8804595532979517669022109375 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082P03AtanValue.lo) = N3.frac (8804595532979517669022109375) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (320052836320345513304375951360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (320052836320345513304375951360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-142656236196335550329311471131693 : Int) * 16002641816017275665218797568 + (8804595532979517669022109375 : Int) * 320052836320345513304375951360000) * (320052836320345513304375951360000 : Int) = (33435674463254803051130716368307 : Int) * 320052836320345513304375951360000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P03AtanValue.lo)) = N3.frac (33435674463254803051130716368307) (320052836320345513304375951360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((278792599721 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-820719028055 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.hi) - (1 : Rat)) = N3.frac (-820719028055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2328690871366019661250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (512084538112552821287001522176000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1390548836517061558599 : Int) * (-820719028055 : Int) * (512084538112552821287001522176000 : Int) = (-228249977913858770759594941498989 : Int) * 2328690871366019661250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.hi) - (1 : Rat))) = N3.frac (-228249977913858770759594941498989) (512084538112552821287001522176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (529773709401 : Int) * (16002641816017275665218797568 : Int) = (8804595533012756749696640625 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082P03AtanValue.hi) = N3.frac (8804595533012756749696640625) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (512084538112552821287001522176000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (512084538112552821287001522176000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-228249977913858770759594941498989 : Int) * 16002641816017275665218797568 + (8804595533012756749696640625 : Int) * 512084538112552821287001522176000) * (512084538112552821287001522176000 : Int) = (53497079142549445230697558501011 : Int) * 512084538112552821287001522176000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P03AtanValue.hi)) = N3.frac (53497079142549445230697558501011) (512084538112552821287001522176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (320052836320345513304375951360000 : Nat) := by decide +kernel
  have hInt79 : (114865136886 : Int) * 320052836320345513304375951360000 ≤ (33435674463254803051130716368307 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (33435674463254803051130716368307 : Int) * 1099511627776 < ((114865136886 : Int)+1) * 320052836320345513304375951360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P03AtanValue.lo))) = N3.frac (114865136886) 1099511627776 := root129_rdn_cert (114865136886 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (512084538112552821287001522176000 : Nat) := by decide +kernel
  have hInt83 : ((114865136890 : Int)-1) * 512084538112552821287001522176000 < (53497079142549445230697558501011 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (53497079142549445230697558501011 : Int) * 1099511627776 ≤ (114865136890 : Int) * 512084538112552821287001522176000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P03AtanValue.hi))) = N3.frac (114865136890) 1099511627776 := root129_rup_cert (114865136890 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082P03.g.lo = N3.frac (57432568443) (549755813888) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (114865136886 : Int) * 549755813888 = (57432568443 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P03AtanValue.lo))) = q11EdgeS005G006082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082P03.g.hi = N3.frac (57432568445) (549755813888) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (114865136890 : Int) * 549755813888 = (57432568445 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P03AtanValue.hi))) = q11EdgeS005G006082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082P03.l.lo = N3.frac (34849074965) (137438953472) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (34849074965 : Int) * 137438953472 = (34849074965 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.lo) = q11EdgeS005G006082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082P03.l.hi = N3.frac (278792599721) (1099511627776) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (278792599721 : Int) * 1099511627776 = (278792599721 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P03LogValue.hi) = q11EdgeS005G006082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082P03.a.lo = N3.frac (529773709399) (1099511627776) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (529773709399 : Int) * 1099511627776 = (529773709399 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082P03AtanValue.lo = q11EdgeS005G006082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082P03.a.hi = N3.frac (529773709401) (1099511627776) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (529773709401 : Int) * 1099511627776 = (529773709401 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082P03AtanValue.hi = q11EdgeS005G006082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082P03_exact : edge (q11EdgeS005G006082X - pinnedEdge 3) q11EdgeS005G006082Y = q11EdgeS005G006082P03 := by
  rw [q11EdgeS005G006082P03U_exact]
  exact q11EdgeS005G006082P03AtU_exact

end Li2Lean.P0.Q11Data
end
