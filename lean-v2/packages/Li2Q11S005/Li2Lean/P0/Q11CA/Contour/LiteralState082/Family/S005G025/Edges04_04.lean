/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G025.Coordinates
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

def q11EdgeS005G025082P04U : Rat := ((-24294133449165572900669 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082P04LogArgument : Rat := ((1539063514917944967396131329140197946540647561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082P04AtanArgument : Rat := ((-24294133449165572900669 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082P04U_exact : q11EdgeS005G025082X - pinnedEdge 4 = q11EdgeS005G025082P04U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 32 - (24 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (-24294133449165572900669 : Int) * 41187662129710700845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - pinnedEdge 4) = N3.frac (-24294133449165572900669) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082P04U = N3.frac (-24294133449165572900669) (41187662129710700845000) := by simp only [q11EdgeS005G025082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-24294133449165572900669 : Int) * 41187662129710700845000 = (-24294133449165572900669 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - pinnedEdge 4) = q11EdgeS005G025082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082P04LogArgument_exact : q11EdgeS005G025082P04U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082P04LogArgument := by
  have hBridge1 : q11EdgeS005G025082P04U = N3.frac (-24294133449165572900669) (41187662129710700845000) := by simp only [q11EdgeS005G025082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-24294133449165572900669 : Int) * (-24294133449165572900669 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (590204920045865535889808829140197946540647561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P04U * q11EdgeS005G025082P04U) = N3.frac (590204920045865535889808829140197946540647561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04U ^ 2) = (q11EdgeS005G025082P04U * q11EdgeS005G025082P04U) := pow_two q11EdgeS005G025082P04U
  have hBridge8 : (q11EdgeS005G025082P04U ^ 2) = N3.frac (590204920045865535889808829140197946540647561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6160709682730000000 : Int) * (6160709682730000000 : Int) * (67856940468448201007952587748043348561 : Int) = (37954343794883177260252900000000000000 : Int) * 8237532425942140169 * 8237532425942140169 := by decide +kernel
  have hBridge14 : (q11EdgeS005G025082Y * q11EdgeS005G025082Y) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G025082Y ^ 2) = (q11EdgeS005G025082Y * q11EdgeS005G025082Y) := pow_two q11EdgeS005G025082Y
  have hBridge16 : (q11EdgeS005G025082Y ^ 2) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := hBridge15.trans hBridge14
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((590204920045865535889808829140197946540647561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (1539063514917944967396131329140197946540647561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082P04U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (1539063514917944967396131329140197946540647561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082P04LogArgument = N3.frac (1539063514917944967396131329140197946540647561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1539063514917944967396131329140197946540647561 : Int) * 1696423511711205025198814693701083714025000000 = (1539063514917944967396131329140197946540647561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082P04U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082P04AtanArgument_exact : q11EdgeS005G025082P04U / q11EdgeS005G025082Y = q11EdgeS005G025082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G025082P04U = N3.frac (-24294133449165572900669) (41187662129710700845000) := by simp only [q11EdgeS005G025082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-24294133449165572900669 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (-24294133449165572900669 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P04U / q11EdgeS005G025082Y) = N3.frac (-24294133449165572900669) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082P04AtanArgument = N3.frac (-24294133449165572900669) (30803548413650000000000) := by simp only [q11EdgeS005G025082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-24294133449165572900669 : Int) * 30803548413650000000000 = (-24294133449165572900669 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P04U / q11EdgeS005G025082Y) = q11EdgeS005G025082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082P04LogK : Int := 0
def q11EdgeS005G025082P04LogDown : Rat := ((249380272505 : Rat) / 274877906944)
def q11EdgeS005G025082P04LogUp : Rat := ((997521090021 : Rat) / 1099511627776)
def q11EdgeS005G025082P04LogY : Rat := ((-25497634439 : Rat) / 524258179449)
theorem q11EdgeS005G025082P04LogK_exact : logRed q11EdgeS005G025082P04LogArgument = q11EdgeS005G025082P04LogK := by
  have hBridge1 : q11EdgeS005G025082P04LogArgument = N3.frac (1539063514917944967396131329140197946540647561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-193118033193915058180542679495319226478549959 : Int) * 1539063514917944967396131329140197946540647561 + (175204432684180717289385084937046090267037766 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082P04LogArgument.num = (1539063514917944967396131329140197946540647561 : Int) ∧ q11EdgeS005G025082P04LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (-193118033193915058180542679495319226478549959) (175204432684180717289385084937046090267037766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1539063514917944967396131329140197946540647561 := by decide +kernel
  have hInt6 : (1539063514917944967396131329140197946540647561 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1539063514917944967396131329140197946540647561 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hInt9 : (1696423511711205025198814693701083714025000000 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1696423511711205025198814693701083714025000000 = 150 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1539063514917944967396131329140197946540647561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (1539063514917944967396131329140197946540647561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P04LogArgument / pow2z (0 : Int)) = N3.frac (1539063514917944967396131329140197946540647561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1539063514917944967396131329140197946540647561 : Int) * 3 ≤ (4 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G025082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1696423511711205025198814693701083714025000000 ≤ (1539063514917944967396131329140197946540647561 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 150 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1539063514917944967396131329140197946540647561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G025082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G025082P04LogDown_exact : rdn (q11EdgeS005G025082P04LogArgument / pow2z q11EdgeS005G025082P04LogK) = q11EdgeS005G025082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P04LogArgument = N3.frac (1539063514917944967396131329140197946540647561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1539063514917944967396131329140197946540647561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (1539063514917944967396131329140197946540647561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P04LogArgument / pow2z q11EdgeS005G025082P04LogK) = N3.frac (1539063514917944967396131329140197946540647561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1696423511711205025198814693701083714025000000 : Nat) := by decide +kernel
  have hInt17 : (997521090020 : Int) * 1696423511711205025198814693701083714025000000 ≤ (1539063514917944967396131329140197946540647561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1539063514917944967396131329140197946540647561 : Int) * 1099511627776 < ((997521090020 : Int)+1) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082P04LogArgument / pow2z q11EdgeS005G025082P04LogK)) = N3.frac (997521090020) 1099511627776 := root129_rdn_cert (997521090020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P04LogDown = N3.frac (249380272505) (274877906944) := by simp only [q11EdgeS005G025082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (997521090020 : Int) * 274877906944 = (249380272505 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082P04LogArgument / pow2z q11EdgeS005G025082P04LogK)) = q11EdgeS005G025082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P04LogUp_exact : rup (q11EdgeS005G025082P04LogArgument / pow2z q11EdgeS005G025082P04LogK) = q11EdgeS005G025082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P04LogArgument = N3.frac (1539063514917944967396131329140197946540647561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1539063514917944967396131329140197946540647561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (1539063514917944967396131329140197946540647561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P04LogArgument / pow2z q11EdgeS005G025082P04LogK) = N3.frac (1539063514917944967396131329140197946540647561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1696423511711205025198814693701083714025000000 : Nat) := by decide +kernel
  have hInt17 : ((997521090021 : Int)-1) * 1696423511711205025198814693701083714025000000 < (1539063514917944967396131329140197946540647561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1539063514917944967396131329140197946540647561 : Int) * 1099511627776 ≤ (997521090021 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082P04LogArgument / pow2z q11EdgeS005G025082P04LogK)) = N3.frac (997521090021) 1099511627776 := root129_rup_cert (997521090021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P04LogUp = N3.frac (997521090021) (1099511627776) := by simp only [q11EdgeS005G025082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (997521090021 : Int) * 1099511627776 = (997521090021 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082P04LogArgument / pow2z q11EdgeS005G025082P04LogK)) = q11EdgeS005G025082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P04LogY_exact : logCoordinate q11EdgeS005G025082P04LogDown = q11EdgeS005G025082P04LogY := by
  have hBridge1 : q11EdgeS005G025082P04LogDown = N3.frac (249380272505) (274877906944) := by simp only [q11EdgeS005G025082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((249380272505 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-25497634439 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082P04LogDown - (1 : Rat)) = N3.frac (-25497634439) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((249380272505 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (524258179449 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P04LogDown + (1 : Rat)) = N3.frac (524258179449) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-25497634439 : Int) * 274877906944 * (524258179449 : Int) = (-25497634439 : Int) * 274877906944 * (524258179449 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082P04LogDown - (1 : Rat)) / (q11EdgeS005G025082P04LogDown + (1 : Rat))) = N3.frac (-25497634439) (524258179449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082P04LogDown = ((q11EdgeS005G025082P04LogDown - (1 : Rat)) / (q11EdgeS005G025082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082P04LogDown = N3.frac (-25497634439) (524258179449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-25497634439 : Int) * 524258179449 = (-25497634439 : Int) * 524258179449 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082P04LogDown = q11EdgeS005G025082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082P04LogH0 : Rat := ((201434756118676228964498028131258734319581742480362576957999978355871384163838283243948726040810813390424010826543149764 : Rat) / 201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795)
def q11EdgeS005G025082P04LogH1 : Rat := ((244453871678308746345554439233563926238779983622380685576639802756478475853579073134048004596889 : Rat) / 732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795)
def q11EdgeS005G025082P04LogH2 : Rat := ((533795946246985870890630214638099761827039207886726410877129170608102944 : Rat) / 2664469571808268993494375992093244634358710713023700138781564750944552795)
def q11EdgeS005G025082P04LogH3 : Rat := ((277493046177185970245551208150956031788654567837 : Rat) / 1938877320257605729408178393999991542701923078159)
def q11EdgeS005G025082P04LogH4 : Rat := ((112191266302549727962300 : Rat) / 1007771008636992915126537)
def q11EdgeS005G025082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P04LogP1 : Rat := ((650129361984878844721 : Rat) / 274846638719179885943601)
def q11EdgeS005G025082P04LogP2 : Rat := ((422668187314865629931750245340971629567841 : Rat) / 75540674815231392054864093272726943222152847201)
def q11EdgeS005G025082P04LogP3 : Rat := ((274788998950318853811375349291651212358993626736013008574217361 : Rat) / 20762100559544953196060072665661646501496447114470390691804400656710801)
def q11EdgeS005G025082P04LogP4 : Rat := ((178648396568034339002871984782465246984287120871561333166009843912238982888421401281 : Rat) / 5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401)
def q11EdgeS005G025082P04LogP5 : Rat := ((116144568080397784265179261706431286500212427880974561447268699174408026402138804293149668782043229487601 : Rat) / 1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001)
def q11EdgeS005G025082P04LogP6 : Rat := ((75508993944118336141778550376871885060188792606615554983468790763334739961849093400417582578352973865552930560589353673804321 : Rat) / 431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601)
theorem q11EdgeS005G025082P04LogH6_exact : hsum (q11EdgeS005G025082P04LogY ^ 2) 6 0 = q11EdgeS005G025082P04LogH6 := by
  have hBridge1 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge8 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082P04LogH5_exact : hsum (q11EdgeS005G025082P04LogY ^ 2) 5 1 = q11EdgeS005G025082P04LogH5 := by
  have hBridge1 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge8 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (650129361984878844721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 274846638719179885943601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH6)) = q11EdgeS005G025082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 5 0 q11EdgeS005G025082P04LogH6 q11EdgeS005G025082P04LogH5 q11EdgeS005G025082P04LogH6_exact hBridge32
theorem q11EdgeS005G025082P04LogH4_exact : hsum (q11EdgeS005G025082P04LogY ^ 2) 4 2 = q11EdgeS005G025082P04LogH4 := by
  have hBridge1 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge8 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P04LogH4 = N3.frac (112191266302549727962300) (1007771008636992915126537) := by simp only [q11EdgeS005G025082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3023313025910978745379611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (650129361984878844721 : Int) * (1 : Int) * (3023313025910978745379611 : Int) = (650129361984878844721 : Int) * 274846638719179885943601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH5) = N3.frac (650129361984878844721) (3023313025910978745379611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3023313025910978745379611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1007771008636992915126537 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3023313025910978745379611 + (650129361984878844721 : Int) * 9) * (1007771008636992915126537 : Int) = (112191266302549727962300 : Int) * 9 * 3023313025910978745379611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH5)) = N3.frac (112191266302549727962300) (1007771008636992915126537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1007771008636992915126537 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1007771008636992915126537 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (112191266302549727962300 : Int) * 1007771008636992915126537 = (112191266302549727962300 : Int) * 1007771008636992915126537 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH5)) = q11EdgeS005G025082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 4 1 q11EdgeS005G025082P04LogH5 q11EdgeS005G025082P04LogH4 q11EdgeS005G025082P04LogH5_exact hBridge32
theorem q11EdgeS005G025082P04LogH3_exact : hsum (q11EdgeS005G025082P04LogY ^ 2) 3 3 = q11EdgeS005G025082P04LogH3 := by
  have hBridge1 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge8 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P04LogH3 = N3.frac (277493046177185970245551208150956031788654567837) (1938877320257605729408178393999991542701923078159) := by simp only [q11EdgeS005G025082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P04LogH4 = N3.frac (112191266302549727962300) (1007771008636992915126537) := by simp only [q11EdgeS005G025082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1007771008636992915126537 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (276982474322515104201168341999998791814560439737 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (650129361984878844721 : Int) * (112191266302549727962300 : Int) * (276982474322515104201168341999998791814560439737 : Int) = (72938836381552292054695164422462853442018300 : Int) * 274846638719179885943601 * 1007771008636992915126537 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH4) = N3.frac (72938836381552292054695164422462853442018300) (276982474322515104201168341999998791814560439737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (276982474322515104201168341999998791814560439737 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1938877320257605729408178393999991542701923078159 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 276982474322515104201168341999998791814560439737 + (72938836381552292054695164422462853442018300 : Int) * 7) * (1938877320257605729408178393999991542701923078159 : Int) = (277493046177185970245551208150956031788654567837 : Int) * 7 * 276982474322515104201168341999998791814560439737 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH4)) = N3.frac (277493046177185970245551208150956031788654567837) (1938877320257605729408178393999991542701923078159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1938877320257605729408178393999991542701923078159 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1938877320257605729408178393999991542701923078159 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (277493046177185970245551208150956031788654567837 : Int) * 1938877320257605729408178393999991542701923078159 = (277493046177185970245551208150956031788654567837 : Int) * 1938877320257605729408178393999991542701923078159 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH4)) = q11EdgeS005G025082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 3 2 q11EdgeS005G025082P04LogH4 q11EdgeS005G025082P04LogH3 q11EdgeS005G025082P04LogH4_exact hBridge32
theorem q11EdgeS005G025082P04LogH2_exact : hsum (q11EdgeS005G025082P04LogY ^ 2) 2 4 = q11EdgeS005G025082P04LogH2 := by
  have hBridge1 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge8 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P04LogH2 = N3.frac (533795946246985870890630214638099761827039207886726410877129170608102944) (2664469571808268993494375992093244634358710713023700138781564750944552795) := by simp only [q11EdgeS005G025082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P04LogH3 = N3.frac (277493046177185970245551208150956031788654567837) (1938877320257605729408178393999991542701923078159) := by simp only [q11EdgeS005G025082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1938877320257605729408178393999991542701923078159 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (532893914361653798698875198418648926871742142604740027756312950188910559 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (650129361984878844721 : Int) * (277493046177185970245551208150956031788654567837 : Int) * (532893914361653798698875198418648926871742142604740027756312950188910559 : Int) = (180406377066414438351003243890166991059413056397276624163244083838477 : Int) * 274846638719179885943601 * 1938877320257605729408178393999991542701923078159 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH3) = N3.frac (180406377066414438351003243890166991059413056397276624163244083838477) (532893914361653798698875198418648926871742142604740027756312950188910559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (532893914361653798698875198418648926871742142604740027756312950188910559 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2664469571808268993494375992093244634358710713023700138781564750944552795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 532893914361653798698875198418648926871742142604740027756312950188910559 + (180406377066414438351003243890166991059413056397276624163244083838477 : Int) * 5) * (2664469571808268993494375992093244634358710713023700138781564750944552795 : Int) = (533795946246985870890630214638099761827039207886726410877129170608102944 : Int) * 5 * 532893914361653798698875198418648926871742142604740027756312950188910559 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH3)) = N3.frac (533795946246985870890630214638099761827039207886726410877129170608102944) (2664469571808268993494375992093244634358710713023700138781564750944552795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2664469571808268993494375992093244634358710713023700138781564750944552795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2664469571808268993494375992093244634358710713023700138781564750944552795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (533795946246985870890630214638099761827039207886726410877129170608102944 : Int) * 2664469571808268993494375992093244634358710713023700138781564750944552795 = (533795946246985870890630214638099761827039207886726410877129170608102944 : Int) * 2664469571808268993494375992093244634358710713023700138781564750944552795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH3)) = q11EdgeS005G025082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 2 3 q11EdgeS005G025082P04LogH3 q11EdgeS005G025082P04LogH2 q11EdgeS005G025082P04LogH3_exact hBridge32
theorem q11EdgeS005G025082P04LogH1_exact : hsum (q11EdgeS005G025082P04LogY ^ 2) 1 5 = q11EdgeS005G025082P04LogH1 := by
  have hBridge1 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge8 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P04LogH1 = N3.frac (244453871678308746345554439233563926238779983622380685576639802756478475853579073134048004596889) (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795) := by simp only [q11EdgeS005G025082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P04LogH2 = N3.frac (533795946246985870890630214638099761827039207886726410877129170608102944) (2664469571808268993494375992093244634358710713023700138781564750944552795) := by simp only [q11EdgeS005G025082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2664469571808268993494375992093244634358710713023700138781564750944552795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (650129361984878844721 : Int) * (533795946246985870890630214638099761827039207886726410877129170608102944 : Int) * (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 : Int) = (347036417963667607274638382581134593547253149284303233168821496577171694234536120528158958624 : Int) * 274846638719179885943601 * 2664469571808268993494375992093244634358710713023700138781564750944552795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH2) = N3.frac (347036417963667607274638382581134593547253149284303233168821496577171694234536120528158958624) (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 + (347036417963667607274638382581134593547253149284303233168821496577171694234536120528158958624 : Int) * 3) * (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 : Int) = (244453871678308746345554439233563926238779983622380685576639802756478475853579073134048004596889 : Int) * 3 * 732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH2)) = N3.frac (244453871678308746345554439233563926238779983622380685576639802756478475853579073134048004596889) (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (244453871678308746345554439233563926238779983622380685576639802756478475853579073134048004596889 : Int) * 732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 = (244453871678308746345554439233563926238779983622380685576639802756478475853579073134048004596889 : Int) * 732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH2)) = q11EdgeS005G025082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 1 4 q11EdgeS005G025082P04LogH2 q11EdgeS005G025082P04LogH1 q11EdgeS005G025082P04LogH2_exact hBridge32
theorem q11EdgeS005G025082P04LogH0_exact : hsum (q11EdgeS005G025082P04LogY ^ 2) 0 6 = q11EdgeS005G025082P04LogH0 := by
  have hBridge1 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge8 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P04LogH0 = N3.frac (201434756118676228964498028131258734319581742480362576957999978355871384163838283243948726040810813390424010826543149764) (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795) := by simp only [q11EdgeS005G025082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P04LogH1 = N3.frac (244453871678308746345554439233563926238779983622380685576639802756478475853579073134048004596889) (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795) := by simp only [q11EdgeS005G025082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (650129361984878844721 : Int) * (244453871678308746345554439233563926238779983622380685576639802756478475853579073134048004596889 : Int) * (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 : Int) = (158926639628952309548454692225589731884834600533559309471192341823620346760887124976586748473183675695468335630672969 : Int) * 274846638719179885943601 * 732320505781035236214839402552948374935698191419289147030412943779703912478033611040559536914795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH1) = N3.frac (158926639628952309548454692225589731884834600533559309471192341823620346760887124976586748473183675695468335630672969) (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 + (158926639628952309548454692225589731884834600533559309471192341823620346760887124976586748473183675695468335630672969 : Int) * 1) * (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 : Int) = (201434756118676228964498028131258734319581742480362576957999978355871384163838283243948726040810813390424010826543149764 : Int) * 1 * 201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH1)) = N3.frac (201434756118676228964498028131258734319581742480362576957999978355871384163838283243948726040810813390424010826543149764) (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (201434756118676228964498028131258734319581742480362576957999978355871384163838283243948726040810813390424010826543149764 : Int) * 201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 = (201434756118676228964498028131258734319581742480362576957999978355871384163838283243948726040810813390424010826543149764 : Int) * 201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P04LogY ^ 2) * q11EdgeS005G025082P04LogH1)) = q11EdgeS005G025082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 0 5 q11EdgeS005G025082P04LogH1 q11EdgeS005G025082P04LogH0 q11EdgeS005G025082P04LogH1_exact hBridge32
theorem q11EdgeS005G025082P04LogP0_exact : (q11EdgeS005G025082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P04LogP0 := by
  have hBridge1 : q11EdgeS005G025082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082P04LogP1_exact : (q11EdgeS005G025082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P04LogP1 := by
  have hBridge1 : q11EdgeS005G025082P04LogP1 = N3.frac (650129361984878844721) (274846638719179885943601) := by simp only [q11EdgeS005G025082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge10 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (650129361984878844721 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 1 * 274846638719179885943601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P04LogP0 * (q11EdgeS005G025082P04LogY ^ 2)) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (650129361984878844721 : Int) * 274846638719179885943601 = (650129361984878844721 : Int) * 274846638719179885943601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P04LogP0 * (q11EdgeS005G025082P04LogY ^ 2)) = q11EdgeS005G025082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 0 q11EdgeS005G025082P04LogP0 q11EdgeS005G025082P04LogP1 q11EdgeS005G025082P04LogP0_exact hBridge19
theorem q11EdgeS005G025082P04LogP2_exact : (q11EdgeS005G025082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P04LogP2 := by
  have hBridge1 : q11EdgeS005G025082P04LogP2 = N3.frac (422668187314865629931750245340971629567841) (75540674815231392054864093272726943222152847201) := by simp only [q11EdgeS005G025082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P04LogP1 = N3.frac (650129361984878844721) (274846638719179885943601) := by simp only [q11EdgeS005G025082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge10 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge9.trans hBridge8
  have hInt11 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (75540674815231392054864093272726943222152847201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (650129361984878844721 : Int) * (650129361984878844721 : Int) * (75540674815231392054864093272726943222152847201 : Int) = (422668187314865629931750245340971629567841 : Int) * 274846638719179885943601 * 274846638719179885943601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P04LogP1 * (q11EdgeS005G025082P04LogY ^ 2)) = N3.frac (422668187314865629931750245340971629567841) (75540674815231392054864093272726943222152847201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75540674815231392054864093272726943222152847201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (75540674815231392054864093272726943222152847201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (422668187314865629931750245340971629567841 : Int) * 75540674815231392054864093272726943222152847201 = (422668187314865629931750245340971629567841 : Int) * 75540674815231392054864093272726943222152847201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P04LogP1 * (q11EdgeS005G025082P04LogY ^ 2)) = q11EdgeS005G025082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 1 q11EdgeS005G025082P04LogP1 q11EdgeS005G025082P04LogP2 q11EdgeS005G025082P04LogP1_exact hBridge19
theorem q11EdgeS005G025082P04LogP3_exact : (q11EdgeS005G025082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P04LogP3 := by
  have hBridge1 : q11EdgeS005G025082P04LogP3 = N3.frac (274788998950318853811375349291651212358993626736013008574217361) (20762100559544953196060072665661646501496447114470390691804400656710801) := by simp only [q11EdgeS005G025082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P04LogP2 = N3.frac (422668187314865629931750245340971629567841) (75540674815231392054864093272726943222152847201) := by simp only [q11EdgeS005G025082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge10 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge9.trans hBridge8
  have hInt11 : (75540674815231392054864093272726943222152847201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20762100559544953196060072665661646501496447114470390691804400656710801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (422668187314865629931750245340971629567841 : Int) * (650129361984878844721 : Int) * (20762100559544953196060072665661646501496447114470390691804400656710801 : Int) = (274788998950318853811375349291651212358993626736013008574217361 : Int) * 75540674815231392054864093272726943222152847201 * 274846638719179885943601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P04LogP2 * (q11EdgeS005G025082P04LogY ^ 2)) = N3.frac (274788998950318853811375349291651212358993626736013008574217361) (20762100559544953196060072665661646501496447114470390691804400656710801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20762100559544953196060072665661646501496447114470390691804400656710801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20762100559544953196060072665661646501496447114470390691804400656710801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274788998950318853811375349291651212358993626736013008574217361 : Int) * 20762100559544953196060072665661646501496447114470390691804400656710801 = (274788998950318853811375349291651212358993626736013008574217361 : Int) * 20762100559544953196060072665661646501496447114470390691804400656710801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P04LogP2 * (q11EdgeS005G025082P04LogY ^ 2)) = q11EdgeS005G025082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 2 q11EdgeS005G025082P04LogP2 q11EdgeS005G025082P04LogP3 q11EdgeS005G025082P04LogP2_exact hBridge19
theorem q11EdgeS005G025082P04LogP4_exact : (q11EdgeS005G025082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P04LogP4 := by
  have hBridge1 : q11EdgeS005G025082P04LogP4 = N3.frac (178648396568034339002871984782465246984287120871561333166009843912238982888421401281) (5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401) := by simp only [q11EdgeS005G025082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P04LogP3 = N3.frac (274788998950318853811375349291651212358993626736013008574217361) (20762100559544953196060072665661646501496447114470390691804400656710801) := by simp only [q11EdgeS005G025082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge10 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge9.trans hBridge8
  have hInt11 : (20762100559544953196060072665661646501496447114470390691804400656710801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274788998950318853811375349291651212358993626736013008574217361 : Int) * (650129361984878844721 : Int) * (5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401 : Int) = (178648396568034339002871984782465246984287120871561333166009843912238982888421401281 : Int) * 20762100559544953196060072665661646501496447114470390691804400656710801 * 274846638719179885943601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P04LogP3 * (q11EdgeS005G025082P04LogY ^ 2)) = N3.frac (178648396568034339002871984782465246984287120871561333166009843912238982888421401281) (5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (178648396568034339002871984782465246984287120871561333166009843912238982888421401281 : Int) * 5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401 = (178648396568034339002871984782465246984287120871561333166009843912238982888421401281 : Int) * 5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P04LogP3 * (q11EdgeS005G025082P04LogY ^ 2)) = q11EdgeS005G025082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 3 q11EdgeS005G025082P04LogP3 q11EdgeS005G025082P04LogP4 q11EdgeS005G025082P04LogP3_exact hBridge19
theorem q11EdgeS005G025082P04LogP5_exact : (q11EdgeS005G025082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P04LogP5 := by
  have hBridge1 : q11EdgeS005G025082P04LogP5 = N3.frac (116144568080397784265179261706431286500212427880974561447268699174408026402138804293149668782043229487601) (1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001) := by simp only [q11EdgeS005G025082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P04LogP4 = N3.frac (178648396568034339002871984782465246984287120871561333166009843912238982888421401281) (5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401) := by simp only [q11EdgeS005G025082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge10 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge9.trans hBridge8
  have hInt11 : (5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (178648396568034339002871984782465246984287120871561333166009843912238982888421401281 : Int) * (650129361984878844721 : Int) * (1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001 : Int) = (116144568080397784265179261706431286500212427880974561447268699174408026402138804293149668782043229487601 : Int) * 5706393551540534308167579760152844480018427465604850496340880081400290227101560605510853534401 * 274846638719179885943601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P04LogP4 * (q11EdgeS005G025082P04LogY ^ 2)) = N3.frac (116144568080397784265179261706431286500212427880974561447268699174408026402138804293149668782043229487601) (1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (116144568080397784265179261706431286500212427880974561447268699174408026402138804293149668782043229487601 : Int) * 1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001 = (116144568080397784265179261706431286500212427880974561447268699174408026402138804293149668782043229487601 : Int) * 1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P04LogP4 * (q11EdgeS005G025082P04LogY ^ 2)) = q11EdgeS005G025082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 4 q11EdgeS005G025082P04LogP4 q11EdgeS005G025082P04LogP5 q11EdgeS005G025082P04LogP4_exact hBridge19
theorem q11EdgeS005G025082P04LogP6_exact : (q11EdgeS005G025082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P04LogP6 := by
  have hBridge1 : q11EdgeS005G025082P04LogP6 = N3.frac (75508993944118336141778550376871885060188792606615554983468790763334739961849093400417582578352973865552930560589353673804321) (431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601) := by simp only [q11EdgeS005G025082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P04LogP5 = N3.frac (116144568080397784265179261706431286500212427880974561447268699174408026402138804293149668782043229487601) (1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001) := by simp only [q11EdgeS005G025082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge10 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge9.trans hBridge8
  have hInt11 : (1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (116144568080397784265179261706431286500212427880974561447268699174408026402138804293149668782043229487601 : Int) * (650129361984878844721 : Int) * (431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601 : Int) = (75508993944118336141778550376871885060188792606615554983468790763334739961849093400417582578352973865552930560589353673804321 : Int) * 1568383086849719038869736935888569957826209671790875462196328202706865692081122567160821864615617893881001629799318001 * 274846638719179885943601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P04LogP5 * (q11EdgeS005G025082P04LogY ^ 2)) = N3.frac (75508993944118336141778550376871885060188792606615554983468790763334739961849093400417582578352973865552930560589353673804321) (431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75508993944118336141778550376871885060188792606615554983468790763334739961849093400417582578352973865552930560589353673804321 : Int) * 431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601 = (75508993944118336141778550376871885060188792606615554983468790763334739961849093400417582578352973865552930560589353673804321 : Int) * 431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P04LogP5 * (q11EdgeS005G025082P04LogY ^ 2)) = q11EdgeS005G025082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04LogY ^ 2) 5 q11EdgeS005G025082P04LogP5 q11EdgeS005G025082P04LogP6 q11EdgeS005G025082P04LogP5_exact hBridge19
def q11EdgeS005G025082P04LogPositive : QI := ⟨((-26758840333 : Rat) / 274877906944), ((-53517680665 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082P04LogPositive_exact : logPos q11EdgeS005G025082P04LogArgument q11EdgeS005G025082P04LogK = q11EdgeS005G025082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082P04LogArgument q11EdgeS005G025082P04LogK q11EdgeS005G025082P04LogDown q11EdgeS005G025082P04LogUp q11EdgeS005G025082P04LogY q11EdgeS005G025082P04LogH0 q11EdgeS005G025082P04LogP6 q11EdgeS005G025082P04LogPositive
    q11EdgeS005G025082P04LogDown_exact q11EdgeS005G025082P04LogUp_exact q11EdgeS005G025082P04LogY_exact q11EdgeS005G025082P04LogH0_exact q11EdgeS005G025082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P04LogDown = N3.frac (249380272505) (274877906944) := by simp only [q11EdgeS005G025082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P04LogUp = N3.frac (997521090021) (1099511627776) := by simp only [q11EdgeS005G025082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P04LogY = N3.frac (-25497634439) (524258179449) := by simp only [q11EdgeS005G025082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082P04LogH0 = N3.frac (201434756118676228964498028131258734319581742480362576957999978355871384163838283243948726040810813390424010826543149764) (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795) := by simp only [q11EdgeS005G025082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P04LogP6 = N3.frac (75508993944118336141778550376871885060188792606615554983468790763334739961849093400417582578352973865552930560589353673804321) (431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601) := by simp only [q11EdgeS005G025082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (249380272505 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (524258179449 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-25497634439 : Int) * 1 < (0 : Int) * 524258179449 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082P04LogY) = N3.frac (25497634439) (524258179449) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25497634439) (524258179449))
  have hInt18 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-25497634439 : Int) * (201434756118676228964498028131258734319581742480362576957999978355871384163838283243948726040810813390424010826543149764 : Int) * (105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 : Int) = (-5136109774823124986735834230427173516606518669142922123451088104687920802710482229267543675448353914987277611263375470742101122396 : Int) * 524258179449 * 201275829479047276654949573439033144587696907879829017648528786014047763817077396118972139292337629714728542490912476795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0) = N3.frac (-5136109774823124986735834230427173516606518669142922123451088104687920802710482229267543675448353914987277611263375470742101122396) (105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5136109774823124986735834230427173516606518669142922123451088104687920802710482229267543675448353914987277611263375470742101122396 : Int) * (105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 : Int) = (-10272219549646249973471668460854347033213037338285844246902176209375841605420964458535087350896707829974555222526750941484202244792 : Int) * 1 * 105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) = N3.frac (-10272219549646249973471668460854347033213037338285844246902176209375841605420964458535087350896707829974555222526750941484202244792) (105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (225989257571419335787007545002591389561709761000717658287707186926301290639916891436134747147937867797370478432061631185354113267772213691952069462237849 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25497634439 : Int) * (75508993944118336141778550376871885060188792606615554983468790763334739961849093400417582578352973865552930560589353673804321 : Int) * (225989257571419335787007545002591389561709761000717658287707186926301290639916891436134747147937867797370478432061631185354113267772213691952069462237849 : Int) = (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919 : Int) * 524258179449 * 431064819644656858594392316564524669865452274100104382380575733921783576234937606393829407241557721021098388421305783355623749917876150061601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) = N3.frac (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919) (225989257571419335787007545002591389561709761000717658287707186926301290639916891436134747147937867797370478432061631185354113267772213691952069462237849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (524258179449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-25497634439 : Int) * (-25497634439 : Int) * (274846638719179885943601 : Int) = (650129361984878844721 : Int) * 524258179449 * 524258179449 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) = N3.frac (650129361984878844721) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082P04LogY ^ 2) = (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogY) := pow_two q11EdgeS005G025082P04LogY
  have hBridge39 : (q11EdgeS005G025082P04LogY ^ 2) = N3.frac (650129361984878844721) (274846638719179885943601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 274846638719179885943601 - (650129361984878844721 : Int) * 1) * (274846638719179885943601 : Int) = (274196509357195007098880 : Int) * 1 * 274846638719179885943601 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2)) = N3.frac (274196509357195007098880) (274846638719179885943601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (225989257571419335787007545002591389561709761000717658287707186926301290639916891436134747147937867797370478432061631185354113267772213691952069462237849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (274846638719179885943601 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (225454696724959580674530214511421318730978651685114553147271290767062831793716268500095312827059245103942202946648794865974376590697704024783478451077120 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (274196509357195007098880 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919 : Int) * 274846638719179885943601 * (225454696724959580674530214511421318730978651685114553147271290767062831793716268500095312827059245103942202946648794865974376590697704024783478451077120 : Int) = (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919 : Int) * 225989257571419335787007545002591389561709761000717658287707186926301290639916891436134747147937867797370478432061631185354113267772213691952069462237849 * (274196509357195007098880 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))) = N3.frac (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919) (225454696724959580674530214511421318730978651685114553147271290767062831793716268500095312827059245103942202946648794865974376590697704024783478451077120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (225454696724959580674530214511421318730978651685114553147271290767062831793716268500095312827059245103942202946648794865974376590697704024783478451077120 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (112727348362479790337265107255710659365489325842557276573635645383531415896858134250047656413529622551971101473324397432987188295348852012391739225538560 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919 : Int) * (112727348362479790337265107255710659365489325842557276573635645383531415896858134250047656413529622551971101473324397432987188295348852012391739225538560 : Int) = (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919 : Int) * 1 * 225454696724959580674530214511421318730978651685114553147271290767062831793716268500095312827059245103942202946648794865974376590697704024783478451077120 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2)))) = N3.frac (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919) (112727348362479790337265107255710659365489325842557276573635645383531415896858134250047656413529622551971101473324397432987188295348852012391739225538560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G025082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G025082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G025082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((997521090021 : Int) * 274877906944 - (249380272505 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082P04LogUp - q11EdgeS005G025082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (997521090020 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (249380272505 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (997521090020 : Int) = (1 : Int) * 1099511627776 * (249380272505 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P04LogUp - q11EdgeS005G025082P04LogDown) / q11EdgeS005G025082P04LogDown) = N3.frac (1) (997521090020) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (112727348362479790337265107255710659365489325842557276573635645383531415896858134250047656413529622551971101473324397432987188295348852012391739225538560 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10272219549646249973471668460854347033213037338285844246902176209375841605420964458535087350896707829974555222526750941484202244792 : Int) * 112727348362479790337265107255710659365489325842557276573635645383531415896858134250047656413529622551971101473324397432987188295348852012391739225538560 - (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919 : Int) * 105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955) * (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) = (-120711717594160283862211695091963223308543317238912282008256640443671994162667136455166265269160833293611777884871331371753434778477534445380160250250093 : Int) * 105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 * 112727348362479790337265107255710659365489325842557276573635645383531415896858134250047656413529622551971101473324397432987188295348852012391739225538560 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))))) = N3.frac (-120711717594160283862211695091963223308543317238912282008256640443671994162667136455166265269160833293611777884871331371753434778477534445380160250250093) (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-120711717594160283862211695091963223308543317238912282008256640443671994162667136455166265269160833293611777884871331371753434778477534445380160250250093 : Int) * 1 + (0 : Int) * 1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160) * (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) = (-120711717594160283862211695091963223308543317238912282008256640443671994162667136455166265269160833293611777884871331371753434778477534445380160250250093 : Int) * 1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))))) + ((q11EdgeS005G025082P04LogK : Rat) * L2.lo)) = N3.frac (-120711717594160283862211695091963223308543317238912282008256640443671994162667136455166265269160833293611777884871331371753434778477534445380160250250093) (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (112727348362479790337265107255710659365489325842557276573635645383531415896858134250047656413529622551971101473324397432987188295348852012391739225538560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (248000166397455538741983235962563450604076516853626008461998419843769114973087895350104844109765169614336423241313674352571814249767474427261826296184832 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10272219549646249973471668460854347033213037338285844246902176209375841605420964458535087350896707829974555222526750941484202244792 : Int) * 112727348362479790337265107255710659365489325842557276573635645383531415896858134250047656413529622551971101473324397432987188295348852012391739225538560 + (1925300724443794129099991152800825005601519346208269353979591915048888964136352990007414970530939202332389358039058680369944227276610919 : Int) * 105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955) * (248000166397455538741983235962563450604076516853626008461998419843769114973087895350104844109765169614336423241313674352571814249767474427261826296184832 : Int) = (-24142343518832048301119151465698476621747591124152431754966204772349241322329001075921810853879010626096485240841776011837511583837313261321432032961975 : Int) * 105520499929772691350125301926046642376315568648885823261819792308994773998070530745261751954553764949679470907523014711346158385955 * 112727348362479790337265107255710659365489325842557276573635645383531415896858134250047656413529622551971101473324397432987188295348852012391739225538560 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))))) = N3.frac (-24142343518832048301119151465698476621747591124152431754966204772349241322329001075921810853879010626096485240841776011837511583837313261321432032961975) (248000166397455538741983235962563450604076516853626008461998419843769114973087895350104844109765169614336423241313674352571814249767474427261826296184832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (248000166397455538741983235962563450604076516853626008461998419843769114973087895350104844109765169614336423241313674352571814249767474427261826296184832 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (997521090020 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-24142343518832048301119151465698476621747591124152431754966204772349241322329001075921810853879010626096485240841776011837511583837313261321432032961975 : Int) * 997521090020 + (1 : Int) * 248000166397455538741983235962563450604076516853626008461998419843769114973087895350104844109765169614336423241313674352571814249767474427261826296184832) * (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) = (-120711717592917159184436596626149004117356480495065565150174728955924349550856036563270885318577420952367301636256758240041332213442405491787742005099667 : Int) * 248000166397455538741983235962563450604076516853626008461998419843769114973087895350104844109765169614336423241313674352571814249767474427261826296184832 * 997521090020 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))))) + ((q11EdgeS005G025082P04LogUp - q11EdgeS005G025082P04LogDown) / q11EdgeS005G025082P04LogDown)) = N3.frac (-120711717592917159184436596626149004117356480495065565150174728955924349550856036563270885318577420952367301636256758240041332213442405491787742005099667) (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-120711717592917159184436596626149004117356480495065565150174728955924349550856036563270885318577420952367301636256758240041332213442405491787742005099667 : Int) * 1 + (0 : Int) * 1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160) * (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Int) = (-120711717592917159184436596626149004117356480495065565150174728955924349550856036563270885318577420952367301636256758240041332213442405491787742005099667 : Int) * 1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))))) + ((q11EdgeS005G025082P04LogUp - q11EdgeS005G025082P04LogDown) / q11EdgeS005G025082P04LogDown)) + ((q11EdgeS005G025082P04LogK : Rat) * L2.hi)) = N3.frac (-120711717592917159184436596626149004117356480495065565150174728955924349550856036563270885318577420952367301636256758240041332213442405491787742005099667) (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Nat) := by decide +kernel
  have hInt114 : (-107035361332 : Int) * 1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 ≤ (-120711717594160283862211695091963223308543317238912282008256640443671994162667136455166265269160833293611777884871331371753434778477534445380160250250093 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-120711717594160283862211695091963223308543317238912282008256640443671994162667136455166265269160833293611777884871331371753434778477534445380160250250093 : Int) * 1099511627776 < ((-107035361332 : Int)+1) * 1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))))) + ((q11EdgeS005G025082P04LogK : Rat) * L2.lo))) = N3.frac (-107035361332) 1099511627776 := root129_rdn_cert (-107035361332 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 : Nat) := by decide +kernel
  have hInt118 : ((-107035361330 : Int)-1) * 1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 < (-120711717592917159184436596626149004117356480495065565150174728955924349550856036563270885318577420952367301636256758240041332213442405491787742005099667 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-120711717592917159184436596626149004117356480495065565150174728955924349550856036563270885318577420952367301636256758240041332213442405491787742005099667 : Int) * 1099511627776 ≤ (-107035361330 : Int) * 1240000831987277693709916179812817253020382584268130042309992099218845574865439476750524220548825848071682116206568371762859071248837372136309131480924160 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))))) + ((q11EdgeS005G025082P04LogUp - q11EdgeS005G025082P04LogDown) / q11EdgeS005G025082P04LogDown)) + ((q11EdgeS005G025082P04LogK : Rat) * L2.hi))) = N3.frac (-107035361330) 1099511627776 := root129_rup_cert (-107035361330 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082P04LogPositive.lo = N3.frac (-26758840333) (274877906944) := by simp only [q11EdgeS005G025082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082P04LogPositive.hi = N3.frac (-53517680665) (549755813888) := by simp only [q11EdgeS005G025082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-107035361332 : Int) * 274877906944 = (-26758840333 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))))) + ((q11EdgeS005G025082P04LogK : Rat) * L2.lo))) = q11EdgeS005G025082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-107035361330 : Int) * 549755813888 = (-53517680665 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082P04LogY * q11EdgeS005G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082P04LogY) * q11EdgeS005G025082P04LogP6) / ((1 : Rat) - (q11EdgeS005G025082P04LogY ^ 2))))) + ((q11EdgeS005G025082P04LogUp - q11EdgeS005G025082P04LogDown) / q11EdgeS005G025082P04LogDown)) + ((q11EdgeS005G025082P04LogK : Rat) * L2.hi))) = q11EdgeS005G025082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082P04LogValue : QI := ⟨((-26758840333 : Rat) / 274877906944), ((-53517680665 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082P04LogValue_exact : logI q11EdgeS005G025082P04LogArgument = q11EdgeS005G025082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082P04LogArgument q11EdgeS005G025082P04LogK q11EdgeS005G025082P04LogPositive q11EdgeS005G025082P04LogValue q11EdgeS005G025082P04LogK_exact q11EdgeS005G025082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P04LogArgument = N3.frac (1539063514917944967396131329140197946540647561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (1539063514917944967396131329140197946540647561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P04LogPositive.lo = N3.frac (-26758840333) (274877906944) := by simp only [q11EdgeS005G025082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082P04LogPositive.hi = N3.frac (-53517680665) (549755813888) := by simp only [q11EdgeS005G025082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082P04LogValue.lo = N3.frac (-26758840333) (274877906944) := by simp only [q11EdgeS005G025082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082P04LogValue.hi = N3.frac (-53517680665) (549755813888) := by simp only [q11EdgeS005G025082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-26758840333 : Int) * 274877906944 = (-26758840333 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P04LogPositive.lo = q11EdgeS005G025082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-53517680665 : Int) * 549755813888 = (-53517680665 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082P04LogPositive.hi = q11EdgeS005G025082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082P04AtanMagnitude : Rat := ((24294133449165572900669 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082P04AtanReduced : Rat := ((24294133449165572900669 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082P04AtanRatio : Rat := ((4765888555712291602676 : Rat) / 196096594002096718702007)
def q11EdgeS005G025082P04AtanDown : Rat := ((1670143071 : Rat) / 68719476736)
def q11EdgeS005G025082P04AtanUp : Rat := ((26722289137 : Rat) / 1099511627776)
def q11EdgeS005G025082P04AtanIndex : Nat := 3
theorem q11EdgeS005G025082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082P04AtanArgument = q11EdgeS005G025082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082P04AtanArgument = N3.frac (-24294133449165572900669) (30803548413650000000000) := by simp only [q11EdgeS005G025082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-24294133449165572900669 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082P04AtanArgument) = N3.frac (24294133449165572900669) (30803548413650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-24294133449165572900669) (30803548413650000000000))
  have hBridge8 : q11EdgeS005G025082P04AtanMagnitude = N3.frac (24294133449165572900669) (30803548413650000000000) := by simp only [q11EdgeS005G025082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (24294133449165572900669 : Int) * 30803548413650000000000 = (24294133449165572900669 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082P04AtanArgument) = q11EdgeS005G025082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082P04AtanMagnitude = q11EdgeS005G025082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G025082P04AtanMagnitude = N3.frac (24294133449165572900669) (30803548413650000000000) := by simp only [q11EdgeS005G025082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (24294133449165572900669 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082P04AtanReduced = N3.frac (24294133449165572900669) (30803548413650000000000) := by simp only [q11EdgeS005G025082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (24294133449165572900669 : Int) * 30803548413650000000000 = (24294133449165572900669 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082P04AtanMagnitude = q11EdgeS005G025082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082P04AtanIndex_exact : atIdx q11EdgeS005G025082P04AtanReduced = q11EdgeS005G025082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G025082P04AtanReduced = N3.frac (24294133449165572900669) (30803548413650000000000) := by simp only [q11EdgeS005G025082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 30803548413650000000000 ≤ (24294133449165572900669 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 30803548413650000000000 ≤ (24294133449165572900669 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 30803548413650000000000 ≤ (24294133449165572900669 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G025082P04AtanIndex]
theorem q11EdgeS005G025082P04AtanRatio_exact : (q11EdgeS005G025082P04AtanReduced - (q11EdgeS005G025082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082P04AtanReduced * ((q11EdgeS005G025082P04AtanIndex : Rat) / 4)) = q11EdgeS005G025082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G025082P04AtanReduced = N3.frac (24294133449165572900669) (30803548413650000000000) := by simp only [q11EdgeS005G025082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G025082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G025082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((24294133449165572900669 : Int) * 4 - (3 : Int) * 30803548413650000000000) * (30803548413650000000000 : Int) = (1191472138928072900669 : Int) * 30803548413650000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P04AtanReduced - ((q11EdgeS005G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1191472138928072900669) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24294133449165572900669 : Int) * (3 : Int) * (123214193654600000000000 : Int) = (72882400347496718702007 : Int) * 30803548413650000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P04AtanReduced * ((q11EdgeS005G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (72882400347496718702007) (123214193654600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 123214193654600000000000 + (72882400347496718702007 : Int) * 1) * (123214193654600000000000 : Int) = (196096594002096718702007 : Int) * 1 * 123214193654600000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082P04AtanReduced * ((q11EdgeS005G025082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (196096594002096718702007) (123214193654600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (196096594002096718702007 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (196096594002096718702007 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1191472138928072900669 : Int) * 123214193654600000000000 * (196096594002096718702007 : Int) = (4765888555712291602676 : Int) * 30803548413650000000000 * (196096594002096718702007 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082P04AtanReduced - ((q11EdgeS005G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P04AtanReduced * ((q11EdgeS005G025082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4765888555712291602676) (196096594002096718702007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082P04AtanRatio = N3.frac (4765888555712291602676) (196096594002096718702007) := by simp only [q11EdgeS005G025082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (196096594002096718702007 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (196096594002096718702007 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4765888555712291602676 : Int) * 196096594002096718702007 = (4765888555712291602676 : Int) * 196096594002096718702007 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082P04AtanReduced - ((q11EdgeS005G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P04AtanReduced * ((q11EdgeS005G025082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082P04AtanDown_exact : rdn q11EdgeS005G025082P04AtanRatio = q11EdgeS005G025082P04AtanDown := by
  have hBridge1 : q11EdgeS005G025082P04AtanRatio = N3.frac (4765888555712291602676) (196096594002096718702007) := by simp only [q11EdgeS005G025082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (196096594002096718702007 : Nat) := by decide +kernel
  have hInt3 : (26722289136 : Int) * 196096594002096718702007 ≤ (4765888555712291602676 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4765888555712291602676 : Int) * 1099511627776 < ((26722289136 : Int)+1) * 196096594002096718702007 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082P04AtanRatio) = N3.frac (26722289136) 1099511627776 := root129_rdn_cert (26722289136 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26722289136 : Int) * 68719476736 = (1670143071 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082P04AtanRatio) = q11EdgeS005G025082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082P04AtanUp_exact : rup q11EdgeS005G025082P04AtanRatio = q11EdgeS005G025082P04AtanUp := by
  have hBridge1 : q11EdgeS005G025082P04AtanRatio = N3.frac (4765888555712291602676) (196096594002096718702007) := by simp only [q11EdgeS005G025082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (196096594002096718702007 : Nat) := by decide +kernel
  have hInt3 : ((26722289137 : Int)-1) * 196096594002096718702007 < (4765888555712291602676 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4765888555712291602676 : Int) * 1099511627776 ≤ (26722289137 : Int) * 196096594002096718702007 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082P04AtanRatio) = N3.frac (26722289137) 1099511627776 := root129_rup_cert (26722289137 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P04AtanUp = N3.frac (26722289137) (1099511627776) := by simp only [q11EdgeS005G025082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26722289137 : Int) * 1099511627776 = (26722289137 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082P04AtanRatio) = q11EdgeS005G025082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082P04AtanH0 : Rat := ((904010930555813150380661475531240183025716936042895815058719458835763279380322077112114243145634407464110771997 : Rat) / (385 * 2 ^ 360))
def q11EdgeS005G025082P04AtanH1 : Rat := ((191401617050002849732876874229260893217114603549749008300998921586767346457523467529377129 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS005G025082P04AtanH2 : Rat := ((8105626743210280999718253575724676687137165769404881558525932925597 : Rat) / (385 * 2 ^ 216))
def q11EdgeS005G025082P04AtanH3 : Rat := ((245195553895573843075341591652235383707782535 : Rat) / (77 * 2 ^ 144))
def q11EdgeS005G025082P04AtanH4 : Rat := ((51920926910667613551287 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G025082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P04AtanP1 : Rat := ((2789377877609311041 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G025082P04AtanP2 : Rat := ((7780628944096224605325739858684503681 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G025082P04AtanP3 : Rat := ((21703114250548701794880676558912501587896713065438441921 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G025082P04AtanP4 : Rat := ((60538186765707931034654115360060332612901736556186342438167379885302549761 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G025082P04AtanP5 : Rat := ((168863878914846470669971832293039487280662159811881758218327985176099974125181194591829211201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G025082P04AtanP6 : Rat := ((471025168172370137987251850610455031483251225539387977878353056049116946892134896365167664676801027048090170241 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G025082P04AtanH6_exact : hsum (-q11EdgeS005G025082P04AtanDown ^ 2) 6 0 = q11EdgeS005G025082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge8 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (-2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082P04AtanH5_exact : hsum (-q11EdgeS005G025082P04AtanDown ^ 2) 5 1 = q11EdgeS005G025082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge8 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (-2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2789377877609311041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH6)) = q11EdgeS005G025082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P04AtanDown ^ 2) 5 0 q11EdgeS005G025082P04AtanH6 q11EdgeS005G025082P04AtanH5 q11EdgeS005G025082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ac289ea34a08f6ca : q11EdgeS005G025082P04AtanH4 = N3.frac (51920926910667613551287) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanH4_exact : hsum (-q11EdgeS005G025082P04AtanDown ^ 2) 4 2 = q11EdgeS005G025082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge8 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (-2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P04AtanH4 = N3.frac (51920926910667613551287) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ac289ea34a08f6ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2789377877609311041 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-2789377877609311041 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH5) = N3.frac (-2789377877609311041) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-2789377877609311041 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51920926910667613551287 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH5)) = N3.frac (51920926910667613551287) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51920926910667613551287 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51920926910667613551287 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH5)) = q11EdgeS005G025082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P04AtanDown ^ 2) 4 1 q11EdgeS005G025082P04AtanH5 q11EdgeS005G025082P04AtanH4 q11EdgeS005G025082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_24774a7a0a7eeb1d : q11EdgeS005G025082P04AtanH3 = N3.frac (245195553895573843075341591652235383707782535) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanH3_exact : hsum (-q11EdgeS005G025082P04AtanDown ^ 2) 3 3 = q11EdgeS005G025082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge8 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (-2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P04AtanH3 = N3.frac (245195553895573843075341591652235383707782535) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_24774a7a0a7eeb1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P04AtanH4 = N3.frac (51920926910667613551287) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ac289ea34a08f6ca
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2789377877609311041 : Int) * (51920926910667613551287 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-16091898323287354507329906699513265428863 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH4) = N3.frac (-16091898323287354507329906699513265428863) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-16091898323287354507329906699513265428863 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245195553895573843075341591652235383707782535 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH4)) = N3.frac (245195553895573843075341591652235383707782535) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245195553895573843075341591652235383707782535 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245195553895573843075341591652235383707782535 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH4)) = q11EdgeS005G025082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P04AtanDown ^ 2) 3 2 q11EdgeS005G025082P04AtanH4 q11EdgeS005G025082P04AtanH3 q11EdgeS005G025082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a44d67b0a51e547 : q11EdgeS005G025082P04AtanH2 = N3.frac (8105626743210280999718253575724676687137165769404881558525932925597) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanH2_exact : hsum (-q11EdgeS005G025082P04AtanDown ^ 2) 2 4 = q11EdgeS005G025082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge8 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (-2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P04AtanH2 = N3.frac (8105626743210280999718253575724676687137165769404881558525932925597) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7a44d67b0a51e547
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P04AtanH3 = N3.frac (245195553895573843075341591652235383707782535) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_24774a7a0a7eeb1d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2789377877609311041 : Int) * (245195553895573843075341591652235383707782535 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-683943053724475204286911183589320283551315287480001611202468935 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH3) = N3.frac (-683943053724475204286911183589320283551315287480001611202468935) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-683943053724475204286911183589320283551315287480001611202468935 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8105626743210280999718253575724676687137165769404881558525932925597 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH3)) = N3.frac (8105626743210280999718253575724676687137165769404881558525932925597) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8105626743210280999718253575724676687137165769404881558525932925597 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8105626743210280999718253575724676687137165769404881558525932925597 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH3)) = q11EdgeS005G025082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P04AtanDown ^ 2) 2 3 q11EdgeS005G025082P04AtanH3 q11EdgeS005G025082P04AtanH2 q11EdgeS005G025082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4684c8e09169132a : q11EdgeS005G025082P04AtanH1 = N3.frac (191401617050002849732876874229260893217114603549749008300998921586767346457523467529377129) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanH1_exact : hsum (-q11EdgeS005G025082P04AtanDown ^ 2) 1 5 = q11EdgeS005G025082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge8 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (-2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P04AtanH1 = N3.frac (191401617050002849732876874229260893217114603549749008300998921586767346457523467529377129) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4684c8e09169132a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P04AtanH2 = N3.frac (8105626743210280999718253575724676687137165769404881558525932925597) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7a44d67b0a51e547
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2789377877609311041 : Int) * (8105626743210280999718253575724676687137165769404881558525932925597 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-22609655921669165648430435755043407187004835743287637859903172366353297433960683616477 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH2) = N3.frac (-22609655921669165648430435755043407187004835743287637859903172366353297433960683616477) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-22609655921669165648430435755043407187004835743287637859903172366353297433960683616477 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191401617050002849732876874229260893217114603549749008300998921586767346457523467529377129 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH2)) = N3.frac (191401617050002849732876874229260893217114603549749008300998921586767346457523467529377129) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191401617050002849732876874229260893217114603549749008300998921586767346457523467529377129 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191401617050002849732876874229260893217114603549749008300998921586767346457523467529377129 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH2)) = q11EdgeS005G025082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P04AtanDown ^ 2) 1 4 q11EdgeS005G025082P04AtanH2 q11EdgeS005G025082P04AtanH1 q11EdgeS005G025082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c2f73cf97859411 : q11EdgeS005G025082P04AtanH0 = N3.frac (904010930555813150380661475531240183025716936042895815058719458835763279380322077112114243145634407464110771997) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanH0_exact : hsum (-q11EdgeS005G025082P04AtanDown ^ 2) 0 6 = q11EdgeS005G025082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge8 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (-2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P04AtanH0 = N3.frac (904010930555813150380661475531240183025716936042895815058719458835763279380322077112114243145634407464110771997) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_4c2f73cf97859411
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P04AtanH1 = N3.frac (191401617050002849732876874229260893217114603549749008300998921586767346457523467529377129) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4684c8e09169132a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2789377877609311041 : Int) * (191401617050002849732876874229260893217114603549749008300998921586767346457523467529377129 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-177963812112642356788554232654572513920845286807335163587565204137195288802173621409871232501543203184193763 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH1) = N3.frac (-177963812112642356788554232654572513920845286807335163587565204137195288802173621409871232501543203184193763) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-177963812112642356788554232654572513920845286807335163587565204137195288802173621409871232501543203184193763 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904010930555813150380661475531240183025716936042895815058719458835763279380322077112114243145634407464110771997 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH1)) = N3.frac (904010930555813150380661475531240183025716936042895815058719458835763279380322077112114243145634407464110771997) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904010930555813150380661475531240183025716936042895815058719458835763279380322077112114243145634407464110771997 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904010930555813150380661475531240183025716936042895815058719458835763279380322077112114243145634407464110771997 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P04AtanDown ^ 2)) * q11EdgeS005G025082P04AtanH1)) = q11EdgeS005G025082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P04AtanDown ^ 2) 0 5 q11EdgeS005G025082P04AtanH1 q11EdgeS005G025082P04AtanH0 q11EdgeS005G025082P04AtanH1_exact hBridge33
theorem q11EdgeS005G025082P04AtanP0_exact : (q11EdgeS005G025082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G025082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d7a0ad31b4919fd5 : q11EdgeS005G025082P04AtanP1 = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanP1_exact : (q11EdgeS005G025082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G025082P04AtanP1 = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d7a0ad31b4919fd5
  have hBridge2 : q11EdgeS005G025082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge10 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2789377877609311041 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P04AtanP0 * (q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2789377877609311041 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (2789377877609311041 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P04AtanP0 * (q11EdgeS005G025082P04AtanDown ^ 2)) = q11EdgeS005G025082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04AtanDown ^ 2) 0 q11EdgeS005G025082P04AtanP0 q11EdgeS005G025082P04AtanP1 q11EdgeS005G025082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6989fff883a77a05 : q11EdgeS005G025082P04AtanP2 = N3.frac (7780628944096224605325739858684503681) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanP2_exact : (q11EdgeS005G025082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G025082P04AtanP2 = N3.frac (7780628944096224605325739858684503681) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6989fff883a77a05
  have hBridge2 : q11EdgeS005G025082P04AtanP1 = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d7a0ad31b4919fd5
  have hBridge3 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge10 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2789377877609311041 : Int) * (2789377877609311041 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (7780628944096224605325739858684503681 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P04AtanP1 * (q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (7780628944096224605325739858684503681) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7780628944096224605325739858684503681 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (7780628944096224605325739858684503681 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P04AtanP1 * (q11EdgeS005G025082P04AtanDown ^ 2)) = q11EdgeS005G025082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04AtanDown ^ 2) 1 q11EdgeS005G025082P04AtanP1 q11EdgeS005G025082P04AtanP2 q11EdgeS005G025082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d621506b28550fe8 : q11EdgeS005G025082P04AtanP3 = N3.frac (21703114250548701794880676558912501587896713065438441921) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanP3_exact : (q11EdgeS005G025082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G025082P04AtanP3 = N3.frac (21703114250548701794880676558912501587896713065438441921) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d621506b28550fe8
  have hBridge2 : q11EdgeS005G025082P04AtanP2 = N3.frac (7780628944096224605325739858684503681) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6989fff883a77a05
  have hBridge3 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge10 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7780628944096224605325739858684503681 : Int) * (2789377877609311041 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (21703114250548701794880676558912501587896713065438441921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P04AtanP2 * (q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (21703114250548701794880676558912501587896713065438441921) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21703114250548701794880676558912501587896713065438441921 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (21703114250548701794880676558912501587896713065438441921 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P04AtanP2 * (q11EdgeS005G025082P04AtanDown ^ 2)) = q11EdgeS005G025082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04AtanDown ^ 2) 2 q11EdgeS005G025082P04AtanP2 q11EdgeS005G025082P04AtanP3 q11EdgeS005G025082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ee0f5def32b551b : q11EdgeS005G025082P04AtanP4 = N3.frac (60538186765707931034654115360060332612901736556186342438167379885302549761) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanP4_exact : (q11EdgeS005G025082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G025082P04AtanP4 = N3.frac (60538186765707931034654115360060332612901736556186342438167379885302549761) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6ee0f5def32b551b
  have hBridge2 : q11EdgeS005G025082P04AtanP3 = N3.frac (21703114250548701794880676558912501587896713065438441921) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d621506b28550fe8
  have hBridge3 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge10 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21703114250548701794880676558912501587896713065438441921 : Int) * (2789377877609311041 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (60538186765707931034654115360060332612901736556186342438167379885302549761 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P04AtanP3 * (q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (60538186765707931034654115360060332612901736556186342438167379885302549761) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60538186765707931034654115360060332612901736556186342438167379885302549761 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (60538186765707931034654115360060332612901736556186342438167379885302549761 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P04AtanP3 * (q11EdgeS005G025082P04AtanDown ^ 2)) = q11EdgeS005G025082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04AtanDown ^ 2) 3 q11EdgeS005G025082P04AtanP3 q11EdgeS005G025082P04AtanP4 q11EdgeS005G025082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e102e75f6448814f : q11EdgeS005G025082P04AtanP5 = N3.frac (168863878914846470669971832293039487280662159811881758218327985176099974125181194591829211201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanP5_exact : (q11EdgeS005G025082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G025082P04AtanP5 = N3.frac (168863878914846470669971832293039487280662159811881758218327985176099974125181194591829211201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e102e75f6448814f
  have hBridge2 : q11EdgeS005G025082P04AtanP4 = N3.frac (60538186765707931034654115360060332612901736556186342438167379885302549761) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_6ee0f5def32b551b
  have hBridge3 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge10 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60538186765707931034654115360060332612901736556186342438167379885302549761 : Int) * (2789377877609311041 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (168863878914846470669971832293039487280662159811881758218327985176099974125181194591829211201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P04AtanP4 * (q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (168863878914846470669971832293039487280662159811881758218327985176099974125181194591829211201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168863878914846470669971832293039487280662159811881758218327985176099974125181194591829211201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (168863878914846470669971832293039487280662159811881758218327985176099974125181194591829211201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P04AtanP4 * (q11EdgeS005G025082P04AtanDown ^ 2)) = q11EdgeS005G025082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04AtanDown ^ 2) 4 q11EdgeS005G025082P04AtanP4 q11EdgeS005G025082P04AtanP5 q11EdgeS005G025082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_10be219cdd46362b : q11EdgeS005G025082P04AtanP6 = N3.frac (471025168172370137987251850610455031483251225539387977878353056049116946892134896365167664676801027048090170241) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanP6_exact : (q11EdgeS005G025082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G025082P04AtanP6 = N3.frac (471025168172370137987251850610455031483251225539387977878353056049116946892134896365167664676801027048090170241) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_10be219cdd46362b
  have hBridge2 : q11EdgeS005G025082P04AtanP5 = N3.frac (168863878914846470669971832293039487280662159811881758218327985176099974125181194591829211201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e102e75f6448814f
  have hBridge3 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1670143071 : Int) * (1670143071 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2789377877609311041 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P04AtanDown ^ 2) = (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanDown) := pow_two q11EdgeS005G025082P04AtanDown
  have hBridge10 : (q11EdgeS005G025082P04AtanDown ^ 2) = N3.frac (2789377877609311041) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168863878914846470669971832293039487280662159811881758218327985176099974125181194591829211201 : Int) * (2789377877609311041 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (471025168172370137987251850610455031483251225539387977878353056049116946892134896365167664676801027048090170241 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P04AtanP5 * (q11EdgeS005G025082P04AtanDown ^ 2)) = N3.frac (471025168172370137987251850610455031483251225539387977878353056049116946892134896365167664676801027048090170241) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (471025168172370137987251850610455031483251225539387977878353056049116946892134896365167664676801027048090170241 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (471025168172370137987251850610455031483251225539387977878353056049116946892134896365167664676801027048090170241 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P04AtanP5 * (q11EdgeS005G025082P04AtanDown ^ 2)) = q11EdgeS005G025082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P04AtanDown ^ 2) 5 q11EdgeS005G025082P04AtanP5 q11EdgeS005G025082P04AtanP6 q11EdgeS005G025082P04AtanP5_exact hBridge19
def q11EdgeS005G025082P04AtanSeries : QI := ⟨((92689469786095367814283375509320201579191253730557961053962440593508019420611241977818422524323964934720461492498715869471847751704961023867041 : Rat) / (5005 * 2 ^ 468)), ((92689469789564670769657788256452756491197463589247116459587837026092969638857646020048334209633574953160688792496248853310243534796601682429791 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS005G025082P04AtanShifted : QI := ⟨((242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681 : Rat) / (477313995361328125 * 2 ^ 468)), ((242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS005G025082P04AtanPositive : QI := ⟨((242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681 : Rat) / (477313995361328125 * 2 ^ 468)), ((242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS005G025082P04AtanValue : QI := ⟨((-367126990611 : Rat) / 549755813888), ((-183563495305 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_09fb47866c4f0187 : q11EdgeS005G025082P04AtanSeries.lo = N3.frac (92689469786095367814283375509320201579191253730557961053962440593508019420611241977818422524323964934720461492498715869471847751704961023867041) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3a83b75ad1d2c70 : q11EdgeS005G025082P04AtanSeries.hi = N3.frac (92689469789564670769657788256452756491197463589247116459587837026092969638857646020048334209633574953160688792496248853310243534796601682429791) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanSeries_exact : atser q11EdgeS005G025082P04AtanRatio = q11EdgeS005G025082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082P04AtanRatio q11EdgeS005G025082P04AtanDown q11EdgeS005G025082P04AtanUp q11EdgeS005G025082P04AtanH0 q11EdgeS005G025082P04AtanP6 q11EdgeS005G025082P04AtanSeries
    q11EdgeS005G025082P04AtanDown_exact q11EdgeS005G025082P04AtanUp_exact q11EdgeS005G025082P04AtanH0_exact q11EdgeS005G025082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P04AtanDown = N3.frac (1670143071) (68719476736) := by simp only [q11EdgeS005G025082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P04AtanUp = N3.frac (26722289137) (1099511627776) := by simp only [q11EdgeS005G025082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P04AtanH0 = N3.frac (904010930555813150380661475531240183025716936042895815058719458835763279380322077112114243145634407464110771997) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_4c2f73cf97859411
  have hBridge7 : q11EdgeS005G025082P04AtanP6 = N3.frac (471025168172370137987251850610455031483251225539387977878353056049116946892134896365167664676801027048090170241) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_10be219cdd46362b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 68719476736 ≤ (1670143071 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1670143071 : Int) * (904010930555813150380661475531240183025716936042895815058719458835763279380322077112114243145634407464110771997 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (1509827591776053511878942775755136835717172955539392604295217762307419768053282090837125293350090549525375287027250382787 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanH0) = N3.frac (1509827591776053511878942775755136835717172955539392604295217762307419768053282090837125293350090549525375287027250382787) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1670143071 : Int) * (471025168172370137987251850610455031483251225539387977878353056049116946892134896365167664676801027048090170241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (786679420889693719606722564628978590988838886886867068834232637452107304520574081561587860913210689770051381611216550111 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanP6) = N3.frac (786679420889693719606722564628978590988838886886867068834232637452107304520574081561587860913210689770051381611216550111) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (786679420889693719606722564628978590988838886886867068834232637452107304520574081561587860913210689770051381611216550111 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (786679420889693719606722564628978590988838886886867068834232637452107304520574081561587860913210689770051381611216550111 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanP6) / (13 : Rat)) = N3.frac (786679420889693719606722564628978590988838886886867068834232637452107304520574081561587860913210689770051381611216550111) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1509827591776053511878942775755136835717172955539392604295217762307419768053282090837125293350090549525375287027250382787 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (786679420889693719606722564628978590988838886886867068834232637452107304520574081561587860913210689770051381611216550111 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (92689469786095367814283375509320201579191253730557961053962440593508019420611241977818422524323964934720461492498715869471847751704961023867041 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanH0) - ((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanP6) / (13 : Rat))) = N3.frac (92689469786095367814283375509320201579191253730557961053962440593508019420611241977818422524323964934720461492498715869471847751704961023867041) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1509827591776053511878942775755136835717172955539392604295217762307419768053282090837125293350090549525375287027250382787 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (786679420889693719606722564628978590988838886886867068834232637452107304520574081561587860913210689770051381611216550111 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (92689469786095367814889118663405265743288430105322274569023846536410907063613601108656545148804806977522884145401888100594787315545597767452511 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanH0) + ((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanP6) / (13 : Rat))) = N3.frac (92689469786095367814889118663405265743288430105322274569023846536410907063613601108656545148804806977522884145401888100594787315545597767452511) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((26722289137 : Int) * 68719476736 - (1670143071 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082P04AtanUp - q11EdgeS005G025082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((92689469786095367814889118663405265743288430105322274569023846536410907063613601108656545148804806977522884145401888100594787315545597767452511 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (92689469789564670769657788256452756491197463589247116459587837026092969638857646020048334209633574953160688792496248853310243534796601682429791 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanH0) + ((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P04AtanUp - q11EdgeS005G025082P04AtanDown)) = N3.frac (92689469789564670769657788256452756491197463589247116459587837026092969638857646020048334209633574953160688792496248853310243534796601682429791) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G025082P04AtanSeries.lo = N3.frac (92689469786095367814283375509320201579191253730557961053962440593508019420611241977818422524323964934720461492498715869471847751704961023867041) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_09fb47866c4f0187
  have hBridge52 : q11EdgeS005G025082P04AtanSeries.hi = N3.frac (92689469789564670769657788256452756491197463589247116459587837026092969638857646020048334209633574953160688792496248853310243534796601682429791) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3a83b75ad1d2c70
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (92689469786095367814283375509320201579191253730557961053962440593508019420611241977818422524323964934720461492498715869471847751704961023867041 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (92689469786095367814283375509320201579191253730557961053962440593508019420611241977818422524323964934720461492498715869471847751704961023867041 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanH0) - ((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanP6) / (13 : Rat))) = q11EdgeS005G025082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (92689469789564670769657788256452756491197463589247116459587837026092969638857646020048334209633574953160688792496248853310243534796601682429791 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (92689469789564670769657788256452756491197463589247116459587837026092969638857646020048334209633574953160688792496248853310243534796601682429791 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanH0) + ((q11EdgeS005G025082P04AtanDown * q11EdgeS005G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P04AtanUp - q11EdgeS005G025082P04AtanDown)) = q11EdgeS005G025082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9157d7e47e4e7e5f : q11EdgeS005G025082P04AtanShifted.lo = N3.frac (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8e6618ed2a7d3fd : q11EdgeS005G025082P04AtanShifted.hi = N3.frac (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanShifted_exact : atanS q11EdgeS005G025082P04AtanReduced = q11EdgeS005G025082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082P04AtanReduced q11EdgeS005G025082P04AtanRatio q11EdgeS005G025082P04AtanIndex q11EdgeS005G025082P04AtanSeries q11EdgeS005G025082P04AtanShifted
    q11EdgeS005G025082P04AtanIndex_exact q11EdgeS005G025082P04AtanRatio_exact q11EdgeS005G025082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P04AtanSeries.lo = N3.frac (92689469786095367814283375509320201579191253730557961053962440593508019420611241977818422524323964934720461492498715869471847751704961023867041) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_09fb47866c4f0187
  have hBridge9 : q11EdgeS005G025082P04AtanSeries.hi = N3.frac (92689469789564670769657788256452756491197463589247116459587837026092969638857646020048334209633574953160688792496248853310243534796601682429791) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3a83b75ad1d2c70
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (92689469786095367814283375509320201579191253730557961053962440593508019420611241977818422524323964934720461492498715869471847751704961023867041 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G025082P04AtanSeries.lo) = N3.frac (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (92689469789564670769657788256452756491197463589247116459587837026092969638857646020048334209633574953160688792496248853310243534796601682429791 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G025082P04AtanSeries.hi) = N3.frac (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082P04AtanShifted.lo = N3.frac (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9157d7e47e4e7e5f
  have hBridge21 : q11EdgeS005G025082P04AtanShifted.hi = N3.frac (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c8e6618ed2a7d3fd
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G025082P04AtanSeries.lo) = q11EdgeS005G025082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G025082P04AtanSeries.hi) = q11EdgeS005G025082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ab8f7e2ff654941b : q11EdgeS005G025082P04AtanPositive.lo = N3.frac (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47ab888be5dd23e2 : q11EdgeS005G025082P04AtanPositive.hi = N3.frac (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P04AtanPositive_exact : atanP q11EdgeS005G025082P04AtanMagnitude = q11EdgeS005G025082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082P04AtanMagnitude q11EdgeS005G025082P04AtanReduced q11EdgeS005G025082P04AtanShifted q11EdgeS005G025082P04AtanPositive
    q11EdgeS005G025082P04AtanReduced_exact q11EdgeS005G025082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P04AtanMagnitude = N3.frac (24294133449165572900669) (30803548413650000000000) := by simp only [q11EdgeS005G025082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (24294133449165572900669 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P04AtanShifted.lo = N3.frac (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9157d7e47e4e7e5f
  have hBridge10 : q11EdgeS005G025082P04AtanShifted.hi = N3.frac (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c8e6618ed2a7d3fd
  have hBridge11 : q11EdgeS005G025082P04AtanPositive.lo = N3.frac (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab8f7e2ff654941b
  have hBridge12 : q11EdgeS005G025082P04AtanPositive.hi = N3.frac (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_47ab888be5dd23e2
  have hInt13 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G025082P04AtanShifted.lo = q11EdgeS005G025082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G025082P04AtanShifted.hi = q11EdgeS005G025082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G025082P04AtanValue_exact : atanI q11EdgeS005G025082P04AtanArgument = q11EdgeS005G025082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082P04AtanArgument q11EdgeS005G025082P04AtanMagnitude q11EdgeS005G025082P04AtanPositive q11EdgeS005G025082P04AtanValue
    q11EdgeS005G025082P04AtanMagnitude_exact q11EdgeS005G025082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P04AtanArgument = N3.frac (-24294133449165572900669) (30803548413650000000000) := by simp only [q11EdgeS005G025082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-24294133449165572900669 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P04AtanPositive.lo = N3.frac (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ab8f7e2ff654941b
  have hBridge10 : q11EdgeS005G025082P04AtanPositive.hi = N3.frac (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_47ab888be5dd23e2
  have hBridge11 : (-q11EdgeS005G025082P04AtanPositive.hi) = N3.frac (-242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759) (((477313995361328125 * 2 ^ 468 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-734253981222 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) ≤ (-242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 362489568187407396545077983817191175679624638519983389235180734414670763077453095484860741938302052708478053611935559466911352946098604825740539872014044758016 rfl
  have hInt14 : (-242934179935520827180477087823059290392648747294345750258105121580970788423283627435470651207710966210964891717827080409828931012961473977543523875274567635759 : Int) * 1099511627776 < ((-734253981222 : Int)+1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1293213322543852174858582030755093764372862504019299935705110275239200623302565139897878943936611854683588452000662588822715169023030502259460127985955241983 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082P04AtanPositive.hi)) = N3.frac (-734253981222) 1099511627776 := root129_rdn_cert (-734253981222 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082P04AtanPositive.lo) = N3.frac (-242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681) (((477313995361328125 * 2 ^ 468 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-734253981220 : Int)-1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) < (-242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 362489568650907568153755460532888546973049931779842651857091989346836998798104252545122013900435946650856825434898612107010892128634342125576389291738392428543 rfl
  have hInt19 : (-242934179935189968667676017448934921599372554447723768019344126892085824752910958978721156465671815429868157074224740104198417478131382449762429890472434281681 : Int) * 1099511627776 ≤ (-734253981220 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1293212859043680566181105315057722470947569244160037313793855343072964902651408079636606981802717912304816629037609948723175986487293202423610708261607571456 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082P04AtanPositive.lo)) = N3.frac (-734253981220) 1099511627776 := root129_rup_cert (-734253981220 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P04AtanValue.lo = N3.frac (-367126990611) (549755813888) := by simp only [q11EdgeS005G025082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082P04AtanValue.hi = N3.frac (-183563495305) (274877906944) := by simp only [q11EdgeS005G025082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-734253981222 : Int) * 549755813888 = (-367126990611 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082P04AtanPositive.hi)) = q11EdgeS005G025082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-734253981220 : Int) * 274877906944 = (-183563495305 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082P04AtanPositive.lo)) = q11EdgeS005G025082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082P04 : EV := ⟨⟨((65483442767 : Rat) / 549755813888), ((130966885537 : Rat) / 1099511627776)⟩, ⟨((-26758840333 : Rat) / 549755813888), ((-53517680665 : Rat) / 1099511627776)⟩, ⟨((-367126990611 : Rat) / 549755813888), ((-183563495305 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G025082P04AtU_exact : edge q11EdgeS005G025082P04U q11EdgeS005G025082Y = q11EdgeS005G025082P04 := by
  refine q11Edge082_exact q11EdgeS005G025082P04U q11EdgeS005G025082Y q11EdgeS005G025082P04LogArgument q11EdgeS005G025082P04AtanArgument q11EdgeS005G025082P04LogValue q11EdgeS005G025082P04AtanValue q11EdgeS005G025082P04
    q11EdgeS005G025082P04LogArgument_exact q11EdgeS005G025082P04AtanArgument_exact q11EdgeS005G025082P04LogValue_exact q11EdgeS005G025082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P04U = N3.frac (-24294133449165572900669) (41187662129710700845000) := by simp only [q11EdgeS005G025082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (41187662129710700845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-24294133449165572900669 : Int) * 1 < (0 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082P04LogValue.lo = N3.frac (-26758840333) (274877906944) := by simp only [q11EdgeS005G025082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082P04LogValue.hi = N3.frac (-53517680665) (549755813888) := by simp only [q11EdgeS005G025082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-26758840333 : Int) * (549755813888 : Int) = (-26758840333 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.lo) = N3.frac (-26758840333) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-53517680665 : Int) * (1099511627776 : Int) = (-53517680665 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.hi) = N3.frac (-53517680665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082P04AtanValue.lo = N3.frac (-367126990611) (549755813888) := by simp only [q11EdgeS005G025082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082P04AtanValue.hi = N3.frac (-183563495305) (274877906944) := by simp only [q11EdgeS005G025082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-53517680665 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1153029308441 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1153029308441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-24294133449165572900669 : Int) * (-1153029308441 : Int) * (45286313432526123538051728670720000 : Int) = (28011847890064746550163947456247029 : Int) * 41187662129710700845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.hi) - (1 : Rat))) = N3.frac (28011847890064746550163947456247029) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-367126990611 : Int) * (35379932369161034014102913024 : Int) = (-17670021920693074209750234375 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082P04AtanValue.lo) = N3.frac (-17670021920693074209750234375) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((28011847890064746550163947456247029 : Int) * 35379932369161034014102913024 + (-17670021920693074209750234375 : Int) * 45286313432526123538051728670720000) * (45286313432526123538051728670720000 : Int) = (5394219831577611561683647456247029 : Int) * 45286313432526123538051728670720000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P04AtanValue.lo)) = N3.frac (5394219831577611561683647456247029) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-26758840333 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-576514654221 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.lo) - (1 : Rat)) = N3.frac (-576514654221) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (22643156716263061769025864335360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-24294133449165572900669 : Int) * (-576514654221 : Int) * (22643156716263061769025864335360000 : Int) = (14005923945044520341806556514573849 : Int) * 41187662129710700845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.lo) - (1 : Rat))) = N3.frac (14005923945044520341806556514573849) (22643156716263061769025864335360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-183563495305 : Int) * (17689966184580517007051456512 : Int) = (-8835010960322471832676953125 : Int) * 8237532425942140169 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082P04AtanValue.hi) = N3.frac (-8835010960322471832676953125) (17689966184580517007051456512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22643156716263061769025864335360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (22643156716263061769025864335360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((14005923945044520341806556514573849 : Int) * 17689966184580517007051456512 + (-8835010960322471832676953125 : Int) * 22643156716263061769025864335360000) * (22643156716263061769025864335360000 : Int) = (2697109915831756395980056514573849 : Int) * 22643156716263061769025864335360000 * 17689966184580517007051456512 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P04AtanValue.hi)) = N3.frac (2697109915831756395980056514573849) (22643156716263061769025864335360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (45286313432526123538051728670720000 : Nat) := by decide +kernel
  have hInt79 : (130966885534 : Int) * 45286313432526123538051728670720000 ≤ (5394219831577611561683647456247029 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5394219831577611561683647456247029 : Int) * 1099511627776 < ((130966885534 : Int)+1) * 45286313432526123538051728670720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P04AtanValue.lo))) = N3.frac (130966885534) 1099511627776 := root129_rdn_cert (130966885534 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22643156716263061769025864335360000 : Nat) := by decide +kernel
  have hInt83 : ((130966885537 : Int)-1) * 22643156716263061769025864335360000 < (2697109915831756395980056514573849 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2697109915831756395980056514573849 : Int) * 1099511627776 ≤ (130966885537 : Int) * 22643156716263061769025864335360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P04AtanValue.hi))) = N3.frac (130966885537) 1099511627776 := root129_rup_cert (130966885537 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082P04.g.lo = N3.frac (65483442767) (549755813888) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (130966885534 : Int) * 549755813888 = (65483442767 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P04AtanValue.lo))) = q11EdgeS005G025082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082P04.g.hi = N3.frac (130966885537) (1099511627776) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (130966885537 : Int) * 1099511627776 = (130966885537 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P04AtanValue.hi))) = q11EdgeS005G025082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082P04.l.lo = N3.frac (-26758840333) (549755813888) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-26758840333 : Int) * 549755813888 = (-26758840333 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.lo) = q11EdgeS005G025082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082P04.l.hi = N3.frac (-53517680665) (1099511627776) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-53517680665 : Int) * 1099511627776 = (-53517680665 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P04LogValue.hi) = q11EdgeS005G025082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082P04.a.lo = N3.frac (-367126990611) (549755813888) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-367126990611 : Int) * 549755813888 = (-367126990611 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082P04AtanValue.lo = q11EdgeS005G025082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082P04.a.hi = N3.frac (-183563495305) (274877906944) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-183563495305 : Int) * 274877906944 = (-183563495305 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082P04AtanValue.hi = q11EdgeS005G025082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082P04_exact : edge (q11EdgeS005G025082X - pinnedEdge 4) q11EdgeS005G025082Y = q11EdgeS005G025082P04 := by
  rw [q11EdgeS005G025082P04U_exact]
  exact q11EdgeS005G025082P04AtU_exact

end Li2Lean.P0.Q11Data
end
