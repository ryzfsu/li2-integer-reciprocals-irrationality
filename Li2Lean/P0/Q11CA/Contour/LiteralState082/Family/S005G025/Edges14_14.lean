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

def q11EdgeS005G025082E0U : Rat := ((6596613148117452733081 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082E0LogArgument : Rat := ((992373899897995481896957613442484196631752561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082E0AtanArgument : Rat := ((6596613148117452733081 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082E0U_exact : q11EdgeS005G025082X = q11EdgeS005G025082E0U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E0U = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6596613148117452733081 : Int) * 41187662129710700845000 = (6596613148117452733081 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082X = q11EdgeS005G025082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G025082E0LogArgument_exact : q11EdgeS005G025082E0U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082E0LogArgument := by
  have hBridge1 : q11EdgeS005G025082E0U = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6596613148117452733081 : Int) * (6596613148117452733081 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (43515305025916050390635113442484196631752561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E0U * q11EdgeS005G025082E0U) = N3.frac (43515305025916050390635113442484196631752561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0U ^ 2) = (q11EdgeS005G025082E0U * q11EdgeS005G025082E0U) := pow_two q11EdgeS005G025082E0U
  have hBridge8 : (q11EdgeS005G025082E0U ^ 2) = N3.frac (43515305025916050390635113442484196631752561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((43515305025916050390635113442484196631752561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (992373899897995481896957613442484196631752561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082E0U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (992373899897995481896957613442484196631752561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082E0LogArgument = N3.frac (992373899897995481896957613442484196631752561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (992373899897995481896957613442484196631752561 : Int) * 1696423511711205025198814693701083714025000000 = (992373899897995481896957613442484196631752561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082E0U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082E0AtanArgument_exact : q11EdgeS005G025082E0U / q11EdgeS005G025082Y = q11EdgeS005G025082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G025082E0U = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6596613148117452733081 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (6596613148117452733081 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E0U / q11EdgeS005G025082Y) = N3.frac (6596613148117452733081) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082E0AtanArgument = N3.frac (6596613148117452733081) (30803548413650000000000) := by simp only [q11EdgeS005G025082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6596613148117452733081 : Int) * 30803548413650000000000 = (6596613148117452733081 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082E0U / q11EdgeS005G025082Y) = q11EdgeS005G025082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082E0LogK : Int := -1
def q11EdgeS005G025082E0LogDown : Rat := ((1286384719979 : Rat) / 1099511627776)
def q11EdgeS005G025082E0LogUp : Rat := ((321596179995 : Rat) / 274877906944)
def q11EdgeS005G025082E0LogY : Rat := ((186873092203 : Rat) / 2385896347755)
theorem q11EdgeS005G025082E0LogK_exact : logRed q11EdgeS005G025082E0LogArgument = q11EdgeS005G025082E0LogK := by
  have hBridge1 : q11EdgeS005G025082E0LogArgument = N3.frac (992373899897995481896957613442484196631752561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (505416903113232434973258538376444414598945041 : Int) * 992373899897995481896957613442484196631752561 + (-295658802035178690532797625165502098966017822 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082E0LogArgument.num = (992373899897995481896957613442484196631752561 : Int) ∧ q11EdgeS005G025082E0LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (505416903113232434973258538376444414598945041) (-295658802035178690532797625165502098966017822) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 992373899897995481896957613442484196631752561 := by decide +kernel
  have hInt6 : (992373899897995481896957613442484196631752561 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 992373899897995481896957613442484196631752561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hInt9 : (1696423511711205025198814693701083714025000000 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1696423511711205025198814693701083714025000000 = 150 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (848211755855602512599407346850541857012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (992373899897995481896957613442484196631752561 : Int) * 2 * (848211755855602512599407346850541857012500000 : Int) = (992373899897995481896957613442484196631752561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G025082E0LogArgument / pow2z (-1 : Int)) = N3.frac (992373899897995481896957613442484196631752561) (848211755855602512599407346850541857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (848211755855602512599407346850541857012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (992373899897995481896957613442484196631752561 : Int) * 3 ≤ (4 : Int) * 848211755855602512599407346850541857012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082E0LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (848211755855602512599407346850541857012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 848211755855602512599407346850541857012500000 ≤ (992373899897995481896957613442484196631752561 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082E0LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (149 : Int) - 150 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082E0LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 992373899897995481896957613442484196631752561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G025082E0LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G025082E0LogDown_exact : rdn (q11EdgeS005G025082E0LogArgument / pow2z q11EdgeS005G025082E0LogK) = q11EdgeS005G025082E0LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G025082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G025082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G025082E0LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G025082E0LogArgument = N3.frac (992373899897995481896957613442484196631752561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (848211755855602512599407346850541857012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (992373899897995481896957613442484196631752561 : Int) * 2 * (848211755855602512599407346850541857012500000 : Int) = (992373899897995481896957613442484196631752561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082E0LogArgument / pow2z q11EdgeS005G025082E0LogK) = N3.frac (992373899897995481896957613442484196631752561) (848211755855602512599407346850541857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (848211755855602512599407346850541857012500000 : Nat) := by decide +kernel
  have hInt18 : (1286384719979 : Int) * 848211755855602512599407346850541857012500000 ≤ (992373899897995481896957613442484196631752561 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (992373899897995481896957613442484196631752561 : Int) * 1099511627776 < ((1286384719979 : Int)+1) * 848211755855602512599407346850541857012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G025082E0LogArgument / pow2z q11EdgeS005G025082E0LogK)) = N3.frac (1286384719979) 1099511627776 := root129_rdn_cert (1286384719979 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082E0LogDown = N3.frac (1286384719979) (1099511627776) := by simp only [q11EdgeS005G025082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1286384719979 : Int) * 1099511627776 = (1286384719979 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G025082E0LogArgument / pow2z q11EdgeS005G025082E0LogK)) = q11EdgeS005G025082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G025082E0LogUp_exact : rup (q11EdgeS005G025082E0LogArgument / pow2z q11EdgeS005G025082E0LogK) = q11EdgeS005G025082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G025082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G025082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G025082E0LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G025082E0LogArgument = N3.frac (992373899897995481896957613442484196631752561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (848211755855602512599407346850541857012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (992373899897995481896957613442484196631752561 : Int) * 2 * (848211755855602512599407346850541857012500000 : Int) = (992373899897995481896957613442484196631752561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G025082E0LogArgument / pow2z q11EdgeS005G025082E0LogK) = N3.frac (992373899897995481896957613442484196631752561) (848211755855602512599407346850541857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (848211755855602512599407346850541857012500000 : Nat) := by decide +kernel
  have hInt25 : ((1286384719980 : Int)-1) * 848211755855602512599407346850541857012500000 < (992373899897995481896957613442484196631752561 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (992373899897995481896957613442484196631752561 : Int) * 1099511627776 ≤ (1286384719980 : Int) * 848211755855602512599407346850541857012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G025082E0LogArgument / pow2z q11EdgeS005G025082E0LogK)) = N3.frac (1286384719980) 1099511627776 := root129_rup_cert (1286384719980 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G025082E0LogUp = N3.frac (321596179995) (274877906944) := by simp only [q11EdgeS005G025082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1286384719980 : Int) * 274877906944 = (321596179995 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G025082E0LogArgument / pow2z q11EdgeS005G025082E0LogK)) = q11EdgeS005G025082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G025082E0LogY_exact : logCoordinate q11EdgeS005G025082E0LogDown = q11EdgeS005G025082E0LogY := by
  have hBridge1 : q11EdgeS005G025082E0LogDown = N3.frac (1286384719979) (1099511627776) := by simp only [q11EdgeS005G025082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1286384719979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186873092203 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082E0LogDown - (1 : Rat)) = N3.frac (186873092203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1286384719979 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2385896347755 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082E0LogDown + (1 : Rat)) = N3.frac (2385896347755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (186873092203 : Int) * 1099511627776 * (2385896347755 : Int) = (186873092203 : Int) * 1099511627776 * (2385896347755 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082E0LogDown - (1 : Rat)) / (q11EdgeS005G025082E0LogDown + (1 : Rat))) = N3.frac (186873092203) (2385896347755) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082E0LogDown = ((q11EdgeS005G025082E0LogDown - (1 : Rat)) / (q11EdgeS005G025082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082E0LogDown = N3.frac (186873092203) (2385896347755) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (186873092203 : Int) * 2385896347755 = (186873092203 : Int) * 2385896347755 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082E0LogDown = q11EdgeS005G025082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082E0LogH0 : Rat := ((65886867697356711239997452071124353887283224505751746166735794685936748529248846284583872271417903563536759093088412837335524 : Rat) / 65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875)
def q11EdgeS005G025082E0LogH1 : Rat := ((3864440598984168872271903544582720425335511981968195189202180767533445463191919534999421627640723161 : Rat) / 11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875)
def q11EdgeS005G025082E0LogH2 : Rat := ((407605539980379768942930465802864046034244120483873252872229535970892758304 : Rat) / 2029093779073569648420583849867277237948441313828253976475497945374262671875)
def q11EdgeS005G025082E0LogH3 : Rat := ((358159595785487284399652189216719410461317188802567 : Rat) / 2495152042975733435872821383172613404371723329048125)
def q11EdgeS005G025082E0LogH4 : Rat := ((6992423241982525031497684 : Rat) / 62617515204537126828940275)
def q11EdgeS005G025082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082E0LogP1 : Rat := ((34921552589510939393209 : Rat) / 5692501382230647893540025)
def q11EdgeS005G025082E0LogP2 : Rat := ((1219514835261978196700740744999734781115317681 : Rat) / 32404571986697836829517160820423550706126277000625)
def q11EdgeS005G025082E0LogP3 : Rat := ((42587351453289941358194432958134541471781957560412018957185409028329 : Rat) / 184463070824869968038234895442479748904403755802568543315954358670387515625)
def q11EdgeS005G025082E0LogP4 : Rat := ((1487216433424049819714835363578829282239706184007470183712886307732281482133223889551217761 : Rat) / 1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625)
def q11EdgeS005G025082E0LogP5 : Rat := ((51935906891802850578591729293767505852869325140831537267522272188040326996012978308376315238778575267132363585049 : Rat) / 5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625)
def q11EdgeS005G025082E0LogP6 : Rat := ((1813682503806036880253457021783435938311444993996474768896518184064580875698673876744644564712218782107786383352455372573491903924532241 : Rat) / 34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625)
theorem q11EdgeS005G025082E0LogH6_exact : hsum (q11EdgeS005G025082E0LogY ^ 2) 6 0 = q11EdgeS005G025082E0LogH6 := by
  have hBridge1 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge8 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082E0LogH5_exact : hsum (q11EdgeS005G025082E0LogY ^ 2) 5 1 = q11EdgeS005G025082E0LogH5 := by
  have hBridge1 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge8 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34921552589510939393209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5692501382230647893540025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH6)) = q11EdgeS005G025082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 5 0 q11EdgeS005G025082E0LogH6 q11EdgeS005G025082E0LogH5 q11EdgeS005G025082E0LogH6_exact hBridge32
theorem q11EdgeS005G025082E0LogH4_exact : hsum (q11EdgeS005G025082E0LogY ^ 2) 4 2 = q11EdgeS005G025082E0LogH4 := by
  have hBridge1 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge8 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E0LogH4 = N3.frac (6992423241982525031497684) (62617515204537126828940275) := by simp only [q11EdgeS005G025082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62617515204537126828940275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34921552589510939393209 : Int) * (1 : Int) * (62617515204537126828940275 : Int) = (34921552589510939393209 : Int) * 5692501382230647893540025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH5) = N3.frac (34921552589510939393209) (62617515204537126828940275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62617515204537126828940275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (62617515204537126828940275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62617515204537126828940275 + (34921552589510939393209 : Int) * 9) * (62617515204537126828940275 : Int) = (6992423241982525031497684 : Int) * 9 * 62617515204537126828940275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH5)) = N3.frac (6992423241982525031497684) (62617515204537126828940275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62617515204537126828940275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62617515204537126828940275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6992423241982525031497684 : Int) * 62617515204537126828940275 = (6992423241982525031497684 : Int) * 62617515204537126828940275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH5)) = q11EdgeS005G025082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 4 1 q11EdgeS005G025082E0LogH5 q11EdgeS005G025082E0LogH4 q11EdgeS005G025082E0LogH5_exact hBridge32
theorem q11EdgeS005G025082E0LogH3_exact : hsum (q11EdgeS005G025082E0LogY ^ 2) 3 3 = q11EdgeS005G025082E0LogH3 := by
  have hBridge1 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge8 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E0LogH3 = N3.frac (358159595785487284399652189216719410461317188802567) (2495152042975733435872821383172613404371723329048125) := by simp only [q11EdgeS005G025082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E0LogH4 = N3.frac (6992423241982525031497684) (62617515204537126828940275) := by simp only [q11EdgeS005G025082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62617515204537126828940275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (356450291853676205124688769024659057767389047006875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34921552589510939393209 : Int) * (6992423241982525031497684 : Int) * (356450291853676205124688769024659057767389047006875 : Int) = (244186275973011324994774313151478956275448827956 : Int) * 5692501382230647893540025 * 62617515204537126828940275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH4) = N3.frac (244186275973011324994774313151478956275448827956) (356450291853676205124688769024659057767389047006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (356450291853676205124688769024659057767389047006875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2495152042975733435872821383172613404371723329048125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 356450291853676205124688769024659057767389047006875 + (244186275973011324994774313151478956275448827956 : Int) * 7) * (2495152042975733435872821383172613404371723329048125 : Int) = (358159595785487284399652189216719410461317188802567 : Int) * 7 * 356450291853676205124688769024659057767389047006875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH4)) = N3.frac (358159595785487284399652189216719410461317188802567) (2495152042975733435872821383172613404371723329048125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2495152042975733435872821383172613404371723329048125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2495152042975733435872821383172613404371723329048125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (358159595785487284399652189216719410461317188802567 : Int) * 2495152042975733435872821383172613404371723329048125 = (358159595785487284399652189216719410461317188802567 : Int) * 2495152042975733435872821383172613404371723329048125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH4)) = q11EdgeS005G025082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 3 2 q11EdgeS005G025082E0LogH4 q11EdgeS005G025082E0LogH3 q11EdgeS005G025082E0LogH4_exact hBridge32
theorem q11EdgeS005G025082E0LogH2_exact : hsum (q11EdgeS005G025082E0LogY ^ 2) 2 4 = q11EdgeS005G025082E0LogH2 := by
  have hBridge1 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge8 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E0LogH2 = N3.frac (407605539980379768942930465802864046034244120483873252872229535970892758304) (2029093779073569648420583849867277237948441313828253976475497945374262671875) := by simp only [q11EdgeS005G025082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E0LogH3 = N3.frac (358159595785487284399652189216719410461317188802567) (2495152042975733435872821383172613404371723329048125) := by simp only [q11EdgeS005G025082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2495152042975733435872821383172613404371723329048125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2029093779073569648420583849867277237948441313828253976475497945374262671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34921552589510939393209 : Int) * (358159595785487284399652189216719410461317188802567 : Int) * (2029093779073569648420583849867277237948441313828253976475497945374262671875 : Int) = (1786784165665839258813695829408598444555857718222457577129946896040223929 : Int) * 5692501382230647893540025 * 2495152042975733435872821383172613404371723329048125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH3) = N3.frac (1786784165665839258813695829408598444555857718222457577129946896040223929) (2029093779073569648420583849867277237948441313828253976475497945374262671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2029093779073569648420583849867277237948441313828253976475497945374262671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2029093779073569648420583849867277237948441313828253976475497945374262671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2029093779073569648420583849867277237948441313828253976475497945374262671875 + (1786784165665839258813695829408598444555857718222457577129946896040223929 : Int) * 5) * (2029093779073569648420583849867277237948441313828253976475497945374262671875 : Int) = (407605539980379768942930465802864046034244120483873252872229535970892758304 : Int) * 5 * 2029093779073569648420583849867277237948441313828253976475497945374262671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH3)) = N3.frac (407605539980379768942930465802864046034244120483873252872229535970892758304) (2029093779073569648420583849867277237948441313828253976475497945374262671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2029093779073569648420583849867277237948441313828253976475497945374262671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2029093779073569648420583849867277237948441313828253976475497945374262671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (407605539980379768942930465802864046034244120483873252872229535970892758304 : Int) * 2029093779073569648420583849867277237948441313828253976475497945374262671875 = (407605539980379768942930465802864046034244120483873252872229535970892758304 : Int) * 2029093779073569648420583849867277237948441313828253976475497945374262671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH3)) = q11EdgeS005G025082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 2 3 q11EdgeS005G025082E0LogH3 q11EdgeS005G025082E0LogH2 q11EdgeS005G025082E0LogH3_exact hBridge32
theorem q11EdgeS005G025082E0LogH1_exact : hsum (q11EdgeS005G025082E0LogY ^ 2) 1 5 = q11EdgeS005G025082E0LogH1 := by
  have hBridge1 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge8 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E0LogH1 = N3.frac (3864440598984168872271903544582720425335511981968195189202180767533445463191919534999421627640723161) (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875) := by simp only [q11EdgeS005G025082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E0LogH2 = N3.frac (407605539980379768942930465802864046034244120483873252872229535970892758304) (2029093779073569648420583849867277237948441313828253976475497945374262671875) := by simp only [q11EdgeS005G025082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2029093779073569648420583849867277237948441313828253976475497945374262671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34921552589510939393209 : Int) * (407605539980379768942930465802864046034244120483873252872229535970892758304 : Int) * (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 : Int) = (14234218300200835856598417230214063405949768029036691260343065125379200607908338033669858055957536 : Int) * 5692501382230647893540025 * 2029093779073569648420583849867277237948441313828253976475497945374262671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH2) = N3.frac (14234218300200835856598417230214063405949768029036691260343065125379200607908338033669858055957536) (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 + (14234218300200835856598417230214063405949768029036691260343065125379200607908338033669858055957536 : Int) * 3) * (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 : Int) = (3864440598984168872271903544582720425335511981968195189202180767533445463191919534999421627640723161 : Int) * 3 * 11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH2)) = N3.frac (3864440598984168872271903544582720425335511981968195189202180767533445463191919534999421627640723161) (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3864440598984168872271903544582720425335511981968195189202180767533445463191919534999421627640723161 : Int) * 11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 = (3864440598984168872271903544582720425335511981968195189202180767533445463191919534999421627640723161 : Int) * 11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH2)) = q11EdgeS005G025082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 1 4 q11EdgeS005G025082E0LogH2 q11EdgeS005G025082E0LogH1 q11EdgeS005G025082E0LogH2_exact hBridge32
theorem q11EdgeS005G025082E0LogH0_exact : hsum (q11EdgeS005G025082E0LogY ^ 2) 0 6 = q11EdgeS005G025082E0LogH0 := by
  have hBridge1 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge8 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082E0LogH0 = N3.frac (65886867697356711239997452071124353887283224505751746166735794685936748529248846284583872271417903563536759093088412837335524) (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875) := by simp only [q11EdgeS005G025082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082E0LogH1 = N3.frac (3864440598984168872271903544582720425335511981968195189202180767533445463191919534999421627640723161) (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875) := by simp only [q11EdgeS005G025082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34921552589510939393209 : Int) * (3864440598984168872271903544582720425335511981968195189202180767533445463191919534999421627640723161 : Int) * (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 : Int) = (134952265606466808186237299284676769616367001100769364907446939226411434749403150353915101765764047789444516063139292413649 : Int) * 5692501382230647893540025 * 11550619142051904109245915382057519085788686641817475493825513107224198787752033590897255308754296875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH1) = N3.frac (134952265606466808186237299284676769616367001100769364907446939226411434749403150353915101765764047789444516063139292413649) (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 + (134952265606466808186237299284676769616367001100769364907446939226411434749403150353915101765764047789444516063139292413649 : Int) * 1) * (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 : Int) = (65886867697356711239997452071124353887283224505751746166735794685936748529248846284583872271417903563536759093088412837335524 : Int) * 1 * 65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH1)) = N3.frac (65886867697356711239997452071124353887283224505751746166735794685936748529248846284583872271417903563536759093088412837335524) (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65886867697356711239997452071124353887283224505751746166735794685936748529248846284583872271417903563536759093088412837335524 : Int) * 65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 = (65886867697356711239997452071124353887283224505751746166735794685936748529248846284583872271417903563536759093088412837335524 : Int) * 65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082E0LogY ^ 2) * q11EdgeS005G025082E0LogH1)) = q11EdgeS005G025082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 0 5 q11EdgeS005G025082E0LogH1 q11EdgeS005G025082E0LogH0 q11EdgeS005G025082E0LogH1_exact hBridge32
theorem q11EdgeS005G025082E0LogP0_exact : (q11EdgeS005G025082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082E0LogP0 := by
  have hBridge1 : q11EdgeS005G025082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082E0LogP1_exact : (q11EdgeS005G025082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082E0LogP1 := by
  have hBridge1 : q11EdgeS005G025082E0LogP1 = N3.frac (34921552589510939393209) (5692501382230647893540025) := by simp only [q11EdgeS005G025082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge10 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (34921552589510939393209 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 1 * 5692501382230647893540025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E0LogP0 * (q11EdgeS005G025082E0LogY ^ 2)) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34921552589510939393209 : Int) * 5692501382230647893540025 = (34921552589510939393209 : Int) * 5692501382230647893540025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E0LogP0 * (q11EdgeS005G025082E0LogY ^ 2)) = q11EdgeS005G025082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 0 q11EdgeS005G025082E0LogP0 q11EdgeS005G025082E0LogP1 q11EdgeS005G025082E0LogP0_exact hBridge19
theorem q11EdgeS005G025082E0LogP2_exact : (q11EdgeS005G025082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082E0LogP2 := by
  have hBridge1 : q11EdgeS005G025082E0LogP2 = N3.frac (1219514835261978196700740744999734781115317681) (32404571986697836829517160820423550706126277000625) := by simp only [q11EdgeS005G025082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E0LogP1 = N3.frac (34921552589510939393209) (5692501382230647893540025) := by simp only [q11EdgeS005G025082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge10 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge9.trans hBridge8
  have hInt11 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32404571986697836829517160820423550706126277000625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34921552589510939393209 : Int) * (34921552589510939393209 : Int) * (32404571986697836829517160820423550706126277000625 : Int) = (1219514835261978196700740744999734781115317681 : Int) * 5692501382230647893540025 * 5692501382230647893540025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E0LogP1 * (q11EdgeS005G025082E0LogY ^ 2)) = N3.frac (1219514835261978196700740744999734781115317681) (32404571986697836829517160820423550706126277000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32404571986697836829517160820423550706126277000625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32404571986697836829517160820423550706126277000625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1219514835261978196700740744999734781115317681 : Int) * 32404571986697836829517160820423550706126277000625 = (1219514835261978196700740744999734781115317681 : Int) * 32404571986697836829517160820423550706126277000625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E0LogP1 * (q11EdgeS005G025082E0LogY ^ 2)) = q11EdgeS005G025082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 1 q11EdgeS005G025082E0LogP1 q11EdgeS005G025082E0LogP2 q11EdgeS005G025082E0LogP1_exact hBridge19
theorem q11EdgeS005G025082E0LogP3_exact : (q11EdgeS005G025082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082E0LogP3 := by
  have hBridge1 : q11EdgeS005G025082E0LogP3 = N3.frac (42587351453289941358194432958134541471781957560412018957185409028329) (184463070824869968038234895442479748904403755802568543315954358670387515625) := by simp only [q11EdgeS005G025082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E0LogP2 = N3.frac (1219514835261978196700740744999734781115317681) (32404571986697836829517160820423550706126277000625) := by simp only [q11EdgeS005G025082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge10 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge9.trans hBridge8
  have hInt11 : (32404571986697836829517160820423550706126277000625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (184463070824869968038234895442479748904403755802568543315954358670387515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1219514835261978196700740744999734781115317681 : Int) * (34921552589510939393209 : Int) * (184463070824869968038234895442479748904403755802568543315954358670387515625 : Int) = (42587351453289941358194432958134541471781957560412018957185409028329 : Int) * 32404571986697836829517160820423550706126277000625 * 5692501382230647893540025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E0LogP2 * (q11EdgeS005G025082E0LogY ^ 2)) = N3.frac (42587351453289941358194432958134541471781957560412018957185409028329) (184463070824869968038234895442479748904403755802568543315954358670387515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184463070824869968038234895442479748904403755802568543315954358670387515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (184463070824869968038234895442479748904403755802568543315954358670387515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42587351453289941358194432958134541471781957560412018957185409028329 : Int) * 184463070824869968038234895442479748904403755802568543315954358670387515625 = (42587351453289941358194432958134541471781957560412018957185409028329 : Int) * 184463070824869968038234895442479748904403755802568543315954358670387515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E0LogP2 * (q11EdgeS005G025082E0LogY ^ 2)) = q11EdgeS005G025082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 2 q11EdgeS005G025082E0LogP2 q11EdgeS005G025082E0LogP3 q11EdgeS005G025082E0LogP2_exact hBridge19
theorem q11EdgeS005G025082E0LogP4_exact : (q11EdgeS005G025082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082E0LogP4 := by
  have hBridge1 : q11EdgeS005G025082E0LogP4 = N3.frac (1487216433424049819714835363578829282239706184007470183712886307732281482133223889551217761) (1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625) := by simp only [q11EdgeS005G025082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E0LogP3 = N3.frac (42587351453289941358194432958134541471781957560412018957185409028329) (184463070824869968038234895442479748904403755802568543315954358670387515625) := by simp only [q11EdgeS005G025082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge10 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge9.trans hBridge8
  have hInt11 : (184463070824869968038234895442479748904403755802568543315954358670387515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42587351453289941358194432958134541471781957560412018957185409028329 : Int) * (34921552589510939393209 : Int) * (1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625 : Int) = (1487216433424049819714835363578829282239706184007470183712886307732281482133223889551217761 : Int) * 184463070824869968038234895442479748904403755802568543315954358670387515625 * 5692501382230647893540025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E0LogP3 * (q11EdgeS005G025082E0LogY ^ 2)) = N3.frac (1487216433424049819714835363578829282239706184007470183712886307732281482133223889551217761) (1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1487216433424049819714835363578829282239706184007470183712886307732281482133223889551217761 : Int) * 1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625 = (1487216433424049819714835363578829282239706184007470183712886307732281482133223889551217761 : Int) * 1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E0LogP3 * (q11EdgeS005G025082E0LogY ^ 2)) = q11EdgeS005G025082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 3 q11EdgeS005G025082E0LogP3 q11EdgeS005G025082E0LogP4 q11EdgeS005G025082E0LogP3_exact hBridge19
theorem q11EdgeS005G025082E0LogP5_exact : (q11EdgeS005G025082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082E0LogP5 := by
  have hBridge1 : q11EdgeS005G025082E0LogP5 = N3.frac (51935906891802850578591729293767505852869325140831537267522272188040326996012978308376315238778575267132363585049) (5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625) := by simp only [q11EdgeS005G025082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E0LogP4 = N3.frac (1487216433424049819714835363578829282239706184007470183712886307732281482133223889551217761) (1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625) := by simp only [q11EdgeS005G025082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge10 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge9.trans hBridge8
  have hInt11 : (1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1487216433424049819714835363578829282239706184007470183712886307732281482133223889551217761 : Int) * (34921552589510939393209 : Int) * (5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625 : Int) = (51935906891802850578591729293767505852869325140831537267522272188040326996012978308376315238778575267132363585049 : Int) * 1050056285641082191749628671096138098708062421983406863075046646111290798886548508263386846250390625 * 5692501382230647893540025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E0LogP4 * (q11EdgeS005G025082E0LogY ^ 2)) = N3.frac (51935906891802850578591729293767505852869325140831537267522272188040326996012978308376315238778575267132363585049) (5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (51935906891802850578591729293767505852869325140831537267522272188040326996012978308376315238778575267132363585049 : Int) * 5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625 = (51935906891802850578591729293767505852869325140831537267522272188040326996012978308376315238778575267132363585049 : Int) * 5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E0LogP4 * (q11EdgeS005G025082E0LogY ^ 2)) = q11EdgeS005G025082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 4 q11EdgeS005G025082E0LogP4 q11EdgeS005G025082E0LogP5 q11EdgeS005G025082E0LogP4_exact hBridge19
theorem q11EdgeS005G025082E0LogP6_exact : (q11EdgeS005G025082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082E0LogP6 := by
  have hBridge1 : q11EdgeS005G025082E0LogP6 = N3.frac (1813682503806036880253457021783435938311444993996474768896518184064580875698673876744644564712218782107786383352455372573491903924532241) (34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625) := by simp only [q11EdgeS005G025082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082E0LogP5 = N3.frac (51935906891802850578591729293767505852869325140831537267522272188040326996012978308376315238778575267132363585049) (5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625) := by simp only [q11EdgeS005G025082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge10 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge9.trans hBridge8
  have hInt11 : (5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51935906891802850578591729293767505852869325140831537267522272188040326996012978308376315238778575267132363585049 : Int) * (34921552589510939393209 : Int) * (34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625 : Int) = (1813682503806036880253457021783435938311444993996474768896518184064580875698673876744644564712218782107786383352455372573491903924532241 : Int) * 5977446857431840402891928615621788828878805227695543345620758886064576099499949375839087015422921774158846779729570322265625 * 5692501382230647893540025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082E0LogP5 * (q11EdgeS005G025082E0LogY ^ 2)) = N3.frac (1813682503806036880253457021783435938311444993996474768896518184064580875698673876744644564712218782107786383352455372573491903924532241) (34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1813682503806036880253457021783435938311444993996474768896518184064580875698673876744644564712218782107786383352455372573491903924532241 : Int) * 34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625 = (1813682503806036880253457021783435938311444993996474768896518184064580875698673876744644564712218782107786383352455372573491903924532241 : Int) * 34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082E0LogP5 * (q11EdgeS005G025082E0LogY ^ 2)) = q11EdgeS005G025082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0LogY ^ 2) 5 q11EdgeS005G025082E0LogP5 q11EdgeS005G025082E0LogP6 q11EdgeS005G025082E0LogP5_exact hBridge19
def q11EdgeS005G025082E0LogPositive : QI := ⟨((-589533446141 : Rat) / 1099511627776), ((-589533446139 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082E0LogPositive_exact : logPos q11EdgeS005G025082E0LogArgument q11EdgeS005G025082E0LogK = q11EdgeS005G025082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082E0LogArgument q11EdgeS005G025082E0LogK q11EdgeS005G025082E0LogDown q11EdgeS005G025082E0LogUp q11EdgeS005G025082E0LogY q11EdgeS005G025082E0LogH0 q11EdgeS005G025082E0LogP6 q11EdgeS005G025082E0LogPositive
    q11EdgeS005G025082E0LogDown_exact q11EdgeS005G025082E0LogUp_exact q11EdgeS005G025082E0LogY_exact q11EdgeS005G025082E0LogH0_exact q11EdgeS005G025082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E0LogDown = N3.frac (1286384719979) (1099511627776) := by simp only [q11EdgeS005G025082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082E0LogUp = N3.frac (321596179995) (274877906944) := by simp only [q11EdgeS005G025082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082E0LogY = N3.frac (186873092203) (2385896347755) := by simp only [q11EdgeS005G025082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082E0LogH0 = N3.frac (65886867697356711239997452071124353887283224505751746166735794685936748529248846284583872271417903563536759093088412837335524) (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875) := by simp only [q11EdgeS005G025082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082E0LogP6 = N3.frac (1813682503806036880253457021783435938311444993996474768896518184064580875698673876744644564712218782107786383352455372573491903924532241) (34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625) := by simp only [q11EdgeS005G025082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1286384719979 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2385896347755 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2385896347755 ≤ (186873092203 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G025082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (186873092203 : Int) * (65886867697356711239997452071124353887283224505751746166735794685936748529248846284583872271417903563536759093088412837335524 : Int) * (156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 : Int) = (12312482702175002998932890322372294697857079482238495165244669971885535435332344294070415940463452934173767050782509632182330217299319372 : Int) * 2385896347755 * 65751915431750244431811214771839677117666857504650976801828347746710337094499443134229957169652139515747314577025273544921875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0) = N3.frac (12312482702175002998932890322372294697857079482238495165244669971885535435332344294070415940463452934173767050782509632182330217299319372) (156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (12312482702175002998932890322372294697857079482238495165244669971885535435332344294070415940463452934173767050782509632182330217299319372 : Int) * (156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 : Int) = (24624965404350005997865780644744589395714158964476990330489339943771070870664688588140831880926905868347534101565019264364660434598638744 : Int) * 1 * 156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) = N3.frac (24624965404350005997865780644744589395714158964476990330489339943771070870664688588140831880926905868347534101565019264364660434598638744) (156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (81183999116545407349408424558731272965328828321339876564743376724747419848228403511295930337513735459867415455261855480708468529669010746479275099852479248046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (186873092203 : Int) * (1813682503806036880253457021783435938311444993996474768896518184064580875698673876744644564712218782107786383352455372573491903924532241 : Int) * (81183999116545407349408424558731272965328828321339876564743376724747419848228403511295930337513735459867415455261855480708468529669010746479275099852479248046875 : Int) = (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923 : Int) * 2385896347755 * 34026624498140993990679836560296303753176046498088695660627712718055264596998303187628884630189648202715585557754151833907847420443108605859619140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) = N3.frac (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923) (81183999116545407349408424558731272965328828321339876564743376724747419848228403511295930337513735459867415455261855480708468529669010746479275099852479248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2385896347755 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (186873092203 : Int) * (186873092203 : Int) * (5692501382230647893540025 : Int) = (34921552589510939393209 : Int) * 2385896347755 * 2385896347755 := by decide +kernel
  have hBridge36 : (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) = N3.frac (34921552589510939393209) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G025082E0LogY ^ 2) = (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogY) := pow_two q11EdgeS005G025082E0LogY
  have hBridge38 : (q11EdgeS005G025082E0LogY ^ 2) = N3.frac (34921552589510939393209) (5692501382230647893540025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5692501382230647893540025 - (34921552589510939393209 : Int) * 1) * (5692501382230647893540025 : Int) = (5657579829641136954146816 : Int) * 1 * 5692501382230647893540025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2)) = N3.frac (5657579829641136954146816) (5692501382230647893540025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81183999116545407349408424558731272965328828321339876564743376724747419848228403511295930337513735459867415455261855480708468529669010746479275099852479248046875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5692501382230647893540025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (80685962997762014649249842165252002256275047668812894595503016264445754320831189472928751395345360016939655794515004668396999177333207040267029525299200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5657579829641136954146816 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923 : Int) * 5692501382230647893540025 * (80685962997762014649249842165252002256275047668812894595503016264445754320831189472928751395345360016939655794515004668396999177333207040267029525299200000000000 : Int) = (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923 : Int) * 81183999116545407349408424558731272965328828321339876564743376724747419848228403511295930337513735459867415455261855480708468529669010746479275099852479248046875 * (5657579829641136954146816 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))) = N3.frac (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923) (80685962997762014649249842165252002256275047668812894595503016264445754320831189472928751395345360016939655794515004668396999177333207040267029525299200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80685962997762014649249842165252002256275047668812894595503016264445754320831189472928751395345360016939655794515004668396999177333207040267029525299200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (40342981498881007324624921082626001128137523834406447297751508132222877160415594736464375697672680008469827897257502334198499588666603520133514762649600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923 : Int) * (40342981498881007324624921082626001128137523834406447297751508132222877160415594736464375697672680008469827897257502334198499588666603520133514762649600000000000 : Int) = (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923 : Int) * 1 * 80685962997762014649249842165252002256275047668812894595503016264445754320831189472928751395345360016939655794515004668396999177333207040267029525299200000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2)))) = N3.frac (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923) (40342981498881007324624921082626001128137523834406447297751508132222877160415594736464375697672680008469827897257502334198499588666603520133514762649600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G025082E0LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G025082E0LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G025082E0LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G025082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((321596179995 : Int) * 1099511627776 - (1286384719979 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G025082E0LogUp - q11EdgeS005G025082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1286384719979 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1286384719979 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1286384719979 : Int) = (1 : Int) * 1099511627776 * (1286384719979 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G025082E0LogUp - q11EdgeS005G025082E0LogDown) / q11EdgeS005G025082E0LogDown) = N3.frac (1) (1286384719979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (40342981498881007324624921082626001128137523834406447297751508132222877160415594736464375697672680008469827897257502334198499588666603520133514762649600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (147924265495897026856958043969628670803170920726156973425088863151483882921523847367036044224799826697722702289944175225394498491777546240489554129715200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((24624965404350005997865780644744589395714158964476990330489339943771070870664688588140831880926905868347534101565019264364660434598638744 : Int) * 40342981498881007324624921082626001128137523834406447297751508132222877160415594736464375697672680008469827897257502334198499588666603520133514762649600000000000 - (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923 : Int) * 156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625) * (147924265495897026856958043969628670803170920726156973425088863151483882921523847367036044224799826697722702289944175225394498491777546240489554129715200000000000 : Int) = (23219617929542323613133233674296719284282863711288847565285237209878076356246861416552072874279961801966295924946211358871457682907533859728852905059667776511133 : Int) * 156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 * 40342981498881007324624921082626001128137523834406447297751508132222877160415594736464375697672680008469827897257502334198499588666603520133514762649600000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))))) = N3.frac (23219617929542323613133233674296719284282863711288847565285237209878076356246861416552072874279961801966295924946211358871457682907533859728852905059667776511133) (147924265495897026856958043969628670803170920726156973425088863151483882921523847367036044224799826697722702289944175225394498491777546240489554129715200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G025082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (147924265495897026856958043969628670803170920726156973425088863151483882921523847367036044224799826697722702289944175225394498491777546240489554129715200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1444572905233369402899980898140904988312216022716376693604383429213709794155506321943711369382810807594948264550236086185493149333765100004780802048000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((23219617929542323613133233674296719284282863711288847565285237209878076356246861416552072874279961801966295924946211358871457682907533859728852905059667776511133 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 147924265495897026856958043969628670803170920726156973425088863151483882921523847367036044224799826697722702289944175225394498491777546240489554129715200000000000) * (1444572905233369402899980898140904988312216022716376693604383429213709794155506321943711369382810807594948264550236086185493149333765100004780802048000000000000000000000 : Int) = (-774547555032612311881659568305205346551769239409140767414042629526647232692979063642501393207969985693976352526145036579516520319459549348431599783842805992042034884939 : Int) * 147924265495897026856958043969628670803170920726156973425088863151483882921523847367036044224799826697722702289944175225394498491777546240489554129715200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))))) + ((q11EdgeS005G025082E0LogK : Rat) * L2.hi)) = N3.frac (-774547555032612311881659568305205346551769239409140767414042629526647232692979063642501393207969985693976352526145036579516520319459549348431599783842805992042034884939) (1444572905233369402899980898140904988312216022716376693604383429213709794155506321943711369382810807594948264550236086185493149333765100004780802048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (40342981498881007324624921082626001128137523834406447297751508132222877160415594736464375697672680008469827897257502334198499588666603520133514762649600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((24624965404350005997865780644744589395714158964476990330489339943771070870664688588140831880926905868347534101565019264364660434598638744 : Int) * 40342981498881007324624921082626001128137523834406447297751508132222877160415594736464375697672680008469827897257502334198499588666603520133514762649600000000000 + (338928457760713428351622744041233803598218480493266010944962159176366547290988765413729421227929260629536731500451297085368869955763131026039216923 : Int) * 156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625) * (88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000 : Int) = (13931770757726885453094087343662778710643499655509140700485312696375003647248492862739324075135797490633180443714496776941476595451695938865117100812315238461141 : Int) * 156877254886508532157186902463782191257439800707154778477475485295302277089671119673840565035383116594443232158773672783158923489306640625 * 40342981498881007324624921082626001128137523834406447297751508132222877160415594736464375697672680008469827897257502334198499588666603520133514762649600000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))))) = N3.frac (13931770757726885453094087343662778710643499655509140700485312696375003647248492862739324075135797490633180443714496776941476595451695938865117100812315238461141) (88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1286384719979 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((13931770757726885453094087343662778710643499655509140700485312696375003647248492862739324075135797490633180443714496776941476595451695938865117100812315238461141 : Int) * 1286384719979 + (1 : Int) * 88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000) * (88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000 : Int) = (13931770757795880799446605522196163115373507856307135817103653810924341951963762206230853549019429865780201916339514487272404560028409961363128055277595238461141 : Int) * 88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000 * 1286384719979 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))))) + ((q11EdgeS005G025082E0LogUp - q11EdgeS005G025082E0LogDown) / q11EdgeS005G025082E0LogDown)) = N3.frac (13931770757795880799446605522196163115373507856307135817103653810924341951963762206230853549019429865780201916339514487272404560028409961363128055277595238461141) (88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G025082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4333718715700108208699942694422714964936648068149130080813150287641129382466518965831134108148432422784844793650708258556479448001295300014342406144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((13931770757795880799446605522196163115373507856307135817103653810924341951963762206230853549019429865780201916339514487272404560028409961363128055277595238461141 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000) * (4333718715700108208699942694422714964936648068149130080813150287641129382466518965831134108148432422784844793650708258556479448001295300014342406144000000000000000000000 : Int) = (-2323642665094395205583678906238093102110485235028418177221892828158399201874313232226796164281899845118030327700179857396354074061022390688798070282345747063100961467423 : Int) * 88754559297538216114174826381777202481902552435694184055053317890890329752914308420221626534879896018633621373966505135236699095066527744293732477829120000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))))) + ((q11EdgeS005G025082E0LogUp - q11EdgeS005G025082E0LogDown) / q11EdgeS005G025082E0LogDown)) + ((q11EdgeS005G025082E0LogK : Rat) * L2.lo)) = N3.frac (-2323642665094395205583678906238093102110485235028418177221892828158399201874313232226796164281899845118030327700179857396354074061022390688798070282345747063100961467423) (4333718715700108208699942694422714964936648068149130080813150287641129382466518965831134108148432422784844793650708258556479448001295300014342406144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1444572905233369402899980898140904988312216022716376693604383429213709794155506321943711369382810807594948264550236086185493149333765100004780802048000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-589533446141 : Int) * 1444572905233369402899980898140904988312216022716376693604383429213709794155506321943711369382810807594948264550236086185493149333765100004780802048000000000000000000000 ≤ (-774547555032612311881659568305205346551769239409140767414042629526647232692979063642501393207969985693976352526145036579516520319459549348431599783842805992042034884939 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-774547555032612311881659568305205346551769239409140767414042629526647232692979063642501393207969985693976352526145036579516520319459549348431599783842805992042034884939 : Int) * 1099511627776 < ((-589533446141 : Int)+1) * 1444572905233369402899980898140904988312216022716376693604383429213709794155506321943711369382810807594948264550236086185493149333765100004780802048000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))))) + ((q11EdgeS005G025082E0LogK : Rat) * L2.hi))) = N3.frac (-589533446141) 1099511627776 := root129_rdn_cert (-589533446141 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4333718715700108208699942694422714964936648068149130080813150287641129382466518965831134108148432422784844793650708258556479448001295300014342406144000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-589533446139 : Int)-1) * 4333718715700108208699942694422714964936648068149130080813150287641129382466518965831134108148432422784844793650708258556479448001295300014342406144000000000000000000000 < (-2323642665094395205583678906238093102110485235028418177221892828158399201874313232226796164281899845118030327700179857396354074061022390688798070282345747063100961467423 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-2323642665094395205583678906238093102110485235028418177221892828158399201874313232226796164281899845118030327700179857396354074061022390688798070282345747063100961467423 : Int) * 1099511627776 ≤ (-589533446139 : Int) * 4333718715700108208699942694422714964936648068149130080813150287641129382466518965831134108148432422784844793650708258556479448001295300014342406144000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))))) + ((q11EdgeS005G025082E0LogUp - q11EdgeS005G025082E0LogDown) / q11EdgeS005G025082E0LogDown)) + ((q11EdgeS005G025082E0LogK : Rat) * L2.lo))) = N3.frac (-589533446139) 1099511627776 := root129_rup_cert (-589533446139 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G025082E0LogPositive.lo = N3.frac (-589533446141) (1099511627776) := by simp only [q11EdgeS005G025082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G025082E0LogPositive.hi = N3.frac (-589533446139) (1099511627776) := by simp only [q11EdgeS005G025082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-589533446141 : Int) * 1099511627776 = (-589533446141 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))))) + ((q11EdgeS005G025082E0LogK : Rat) * L2.hi))) = q11EdgeS005G025082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-589533446139 : Int) * 1099511627776 = (-589533446139 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082E0LogY * q11EdgeS005G025082E0LogP6) / ((1 : Rat) - (q11EdgeS005G025082E0LogY ^ 2))))) + ((q11EdgeS005G025082E0LogUp - q11EdgeS005G025082E0LogDown) / q11EdgeS005G025082E0LogDown)) + ((q11EdgeS005G025082E0LogK : Rat) * L2.lo))) = q11EdgeS005G025082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G025082E0LogValue : QI := ⟨((-589533446141 : Rat) / 1099511627776), ((-589533446139 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082E0LogValue_exact : logI q11EdgeS005G025082E0LogArgument = q11EdgeS005G025082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082E0LogArgument q11EdgeS005G025082E0LogK q11EdgeS005G025082E0LogPositive q11EdgeS005G025082E0LogValue q11EdgeS005G025082E0LogK_exact q11EdgeS005G025082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E0LogArgument = N3.frac (992373899897995481896957613442484196631752561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (992373899897995481896957613442484196631752561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082E0LogPositive.lo = N3.frac (-589533446141) (1099511627776) := by simp only [q11EdgeS005G025082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082E0LogPositive.hi = N3.frac (-589533446139) (1099511627776) := by simp only [q11EdgeS005G025082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082E0LogValue.lo = N3.frac (-589533446141) (1099511627776) := by simp only [q11EdgeS005G025082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082E0LogValue.hi = N3.frac (-589533446139) (1099511627776) := by simp only [q11EdgeS005G025082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-589533446141 : Int) * 1099511627776 = (-589533446141 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082E0LogPositive.lo = q11EdgeS005G025082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-589533446139 : Int) * 1099511627776 = (-589533446139 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082E0LogPositive.hi = q11EdgeS005G025082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082E0AtanMagnitude : Rat := ((6596613148117452733081 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082E0AtanReduced : Rat := ((6596613148117452733081 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082E0AtanRatio : Rat := ((-4417095821180189067676 : Rat) / 129810806802717452733081)
def q11EdgeS005G025082E0AtanDown : Rat := ((-18706640595 : Rat) / 549755813888)
def q11EdgeS005G025082E0AtanUp : Rat := ((-37413281189 : Rat) / 1099511627776)
def q11EdgeS005G025082E0AtanIndex : Nat := 1
theorem q11EdgeS005G025082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082E0AtanArgument = q11EdgeS005G025082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082E0AtanArgument = N3.frac (6596613148117452733081) (30803548413650000000000) := by simp only [q11EdgeS005G025082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 30803548413650000000000 ≤ (6596613148117452733081 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G025082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082E0AtanMagnitude = N3.frac (6596613148117452733081) (30803548413650000000000) := by simp only [q11EdgeS005G025082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6596613148117452733081 : Int) * 30803548413650000000000 = (6596613148117452733081 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082E0AtanArgument = q11EdgeS005G025082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082E0AtanMagnitude = q11EdgeS005G025082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G025082E0AtanMagnitude = N3.frac (6596613148117452733081) (30803548413650000000000) := by simp only [q11EdgeS005G025082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (6596613148117452733081 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082E0AtanReduced = N3.frac (6596613148117452733081) (30803548413650000000000) := by simp only [q11EdgeS005G025082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6596613148117452733081 : Int) * 30803548413650000000000 = (6596613148117452733081 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082E0AtanMagnitude = q11EdgeS005G025082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082E0AtanIndex_exact : atIdx q11EdgeS005G025082E0AtanReduced = q11EdgeS005G025082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G025082E0AtanReduced = N3.frac (6596613148117452733081) (30803548413650000000000) := by simp only [q11EdgeS005G025082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 30803548413650000000000 ≤ (6596613148117452733081 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (6596613148117452733081 : Int) * 8 < (3 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G025082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G025082E0AtanIndex]
theorem q11EdgeS005G025082E0AtanRatio_exact : (q11EdgeS005G025082E0AtanReduced - (q11EdgeS005G025082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082E0AtanReduced * ((q11EdgeS005G025082E0AtanIndex : Rat) / 4)) = q11EdgeS005G025082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G025082E0AtanReduced = N3.frac (6596613148117452733081) (30803548413650000000000) := by simp only [q11EdgeS005G025082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G025082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G025082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G025082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((6596613148117452733081 : Int) * 4 - (1 : Int) * 30803548413650000000000) * (30803548413650000000000 : Int) = (-1104273955295047266919 : Int) * 30803548413650000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082E0AtanReduced - ((q11EdgeS005G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1104273955295047266919) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6596613148117452733081 : Int) * (1 : Int) * (123214193654600000000000 : Int) = (6596613148117452733081 : Int) * 30803548413650000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082E0AtanReduced * ((q11EdgeS005G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (6596613148117452733081) (123214193654600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 123214193654600000000000 + (6596613148117452733081 : Int) * 1) * (123214193654600000000000 : Int) = (129810806802717452733081 : Int) * 1 * 123214193654600000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082E0AtanReduced * ((q11EdgeS005G025082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (129810806802717452733081) (123214193654600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (129810806802717452733081 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (129810806802717452733081 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1104273955295047266919 : Int) * 123214193654600000000000 * (129810806802717452733081 : Int) = (-4417095821180189067676 : Int) * 30803548413650000000000 * (129810806802717452733081 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082E0AtanReduced - ((q11EdgeS005G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082E0AtanReduced * ((q11EdgeS005G025082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4417095821180189067676) (129810806802717452733081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082E0AtanRatio = N3.frac (-4417095821180189067676) (129810806802717452733081) := by simp only [q11EdgeS005G025082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (129810806802717452733081 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (129810806802717452733081 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-4417095821180189067676 : Int) * 129810806802717452733081 = (-4417095821180189067676 : Int) * 129810806802717452733081 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082E0AtanReduced - ((q11EdgeS005G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082E0AtanReduced * ((q11EdgeS005G025082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082E0AtanDown_exact : rdn q11EdgeS005G025082E0AtanRatio = q11EdgeS005G025082E0AtanDown := by
  have hBridge1 : q11EdgeS005G025082E0AtanRatio = N3.frac (-4417095821180189067676) (129810806802717452733081) := by simp only [q11EdgeS005G025082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (129810806802717452733081 : Nat) := by decide +kernel
  have hInt3 : (-37413281190 : Int) * 129810806802717452733081 ≤ (-4417095821180189067676 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4417095821180189067676 : Int) * 1099511627776 < ((-37413281190 : Int)+1) * 129810806802717452733081 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082E0AtanRatio) = N3.frac (-37413281190) 1099511627776 := root129_rdn_cert (-37413281190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-37413281190 : Int) * 549755813888 = (-18706640595 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082E0AtanRatio) = q11EdgeS005G025082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082E0AtanUp_exact : rup q11EdgeS005G025082E0AtanRatio = q11EdgeS005G025082E0AtanUp := by
  have hBridge1 : q11EdgeS005G025082E0AtanRatio = N3.frac (-4417095821180189067676) (129810806802717452733081) := by simp only [q11EdgeS005G025082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (129810806802717452733081 : Nat) := by decide +kernel
  have hInt3 : ((-37413281189 : Int)-1) * 129810806802717452733081 < (-4417095821180189067676 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4417095821180189067676 : Int) * 1099511627776 ≤ (-37413281189 : Int) * 129810806802717452733081 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082E0AtanRatio) = N3.frac (-37413281189) 1099511627776 := root129_rup_cert (-37413281189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082E0AtanUp = N3.frac (-37413281189) (1099511627776) := by simp only [q11EdgeS005G025082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-37413281189 : Int) * 1099511627776 = (-37413281189 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082E0AtanRatio) = q11EdgeS005G025082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082E0AtanH0 : Rat := ((194098197513927262792307953114173086357398166430678470942196936394537588026966189855754213903360973689378624757345678273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS005G025082E0AtanH1 : Rat := ((642018893054107908034160755482758022243838112780320231363146986360083683595528216772042424783797 : Rat) / (231 * 2 ^ 312))
def q11EdgeS005G025082E0AtanH2 : Rat := ((2123981396834767833772766054675684477134523409792980578788144046643154293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G025082E0AtanH3 : Rat := ((1003878376838736374930144932773087368302640138871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G025082E0AtanH4 : Rat := ((3321396558319075712855759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G025082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082E0AtanP1 : Rat := ((349938402350501954025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G025082E0AtanP2 : Rat := ((122456885439621791501623555875343213700625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G025082E0AtanP3 : Rat := ((42852366847559694832858336626865510698217784620842213863765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G025082E0AtanP4 : Rat := ((14995688791572655524083905753332929846375824608802575808240178215488046707125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G025082E0AtanP5 : Rat := ((5247567377868264364391401207189551059015993122569618101725410433164474875835619098816197554753916015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G025082E0AtanP6 : Rat := ((1836325344437833218009344839739243161717145850502615975454676043528471722038335070313824012857579681011694022747304931640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G025082E0AtanH6_exact : hsum (-q11EdgeS005G025082E0AtanDown ^ 2) 6 0 = q11EdgeS005G025082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge8 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (-349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082E0AtanH5_exact : hsum (-q11EdgeS005G025082E0AtanDown ^ 2) 5 1 = q11EdgeS005G025082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge8 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (-349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-349938402350501954025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH6)) = q11EdgeS005G025082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E0AtanDown ^ 2) 5 0 q11EdgeS005G025082E0AtanH6 q11EdgeS005G025082E0AtanH5 q11EdgeS005G025082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_47e1806dfc67f017 : q11EdgeS005G025082E0AtanH4 = N3.frac (3321396558319075712855759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanH4_exact : hsum (-q11EdgeS005G025082E0AtanDown ^ 2) 4 2 = q11EdgeS005G025082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge8 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (-349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E0AtanH4 = N3.frac (3321396558319075712855759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_47e1806dfc67f017
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-349938402350501954025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-349938402350501954025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH5) = N3.frac (-349938402350501954025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-349938402350501954025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321396558319075712855759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH5)) = N3.frac (3321396558319075712855759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321396558319075712855759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321396558319075712855759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH5)) = q11EdgeS005G025082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E0AtanDown ^ 2) 4 1 q11EdgeS005G025082E0AtanH5 q11EdgeS005G025082E0AtanH4 q11EdgeS005G025082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b32f11d37696b7c : q11EdgeS005G025082E0AtanH3 = N3.frac (1003878376838736374930144932773087368302640138871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanH3_exact : hsum (-q11EdgeS005G025082E0AtanDown ^ 2) 3 3 = q11EdgeS005G025082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge8 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (-349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E0AtanH3 = N3.frac (1003878376838736374930144932773087368302640138871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b32f11d37696b7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E0AtanH4 = N3.frac (3321396558319075712855759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_47e1806dfc67f017
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-349938402350501954025 : Int) * (3321396558319075712855759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-129142689465625904984055674193886815830497775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH4) = N3.frac (-129142689465625904984055674193886815830497775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-129142689465625904984055674193886815830497775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003878376838736374930144932773087368302640138871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH4)) = N3.frac (1003878376838736374930144932773087368302640138871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003878376838736374930144932773087368302640138871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003878376838736374930144932773087368302640138871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH4)) = q11EdgeS005G025082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E0AtanDown ^ 2) 3 2 q11EdgeS005G025082E0AtanH4 q11EdgeS005G025082E0AtanH3 q11EdgeS005G025082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbeeb5d4801d222b : q11EdgeS005G025082E0AtanH2 = N3.frac (2123981396834767833772766054675684477134523409792980578788144046643154293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanH2_exact : hsum (-q11EdgeS005G025082E0AtanDown ^ 2) 2 4 = q11EdgeS005G025082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge8 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (-349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E0AtanH2 = N3.frac (2123981396834767833772766054675684477134523409792980578788144046643154293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbeeb5d4801d222b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E0AtanH3 = N3.frac (1003878376838736374930144932773087368302640138871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b32f11d37696b7c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-349938402350501954025 : Int) * (1003878376838736374930144932773087368302640138871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-351295595345162551427750181127872444083630727099696040382682857405775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH3) = N3.frac (-351295595345162551427750181127872444083630727099696040382682857405775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-351295595345162551427750181127872444083630727099696040382682857405775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123981396834767833772766054675684477134523409792980578788144046643154293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH3)) = N3.frac (2123981396834767833772766054675684477134523409792980578788144046643154293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123981396834767833772766054675684477134523409792980578788144046643154293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123981396834767833772766054675684477134523409792980578788144046643154293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH3)) = q11EdgeS005G025082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E0AtanDown ^ 2) 2 3 q11EdgeS005G025082E0AtanH3 q11EdgeS005G025082E0AtanH2 q11EdgeS005G025082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe0f047aabd4aa87 : q11EdgeS005G025082E0AtanH1 = N3.frac (642018893054107908034160755482758022243838112780320231363146986360083683595528216772042424783797) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanH1_exact : hsum (-q11EdgeS005G025082E0AtanDown ^ 2) 1 5 = q11EdgeS005G025082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge8 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (-349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E0AtanH1 = N3.frac (642018893054107908034160755482758022243838112780320231363146986360083683595528216772042424783797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe0f047aabd4aa87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E0AtanH2 = N3.frac (2123981396834767833772766054675684477134523409792980578788144046643154293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbeeb5d4801d222b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-349938402350501954025 : Int) * (2123981396834767833772766054675684477134523409792980578788144046643154293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-148652531326109228738955692017524908835535611588911532495540747564447766476691221517213475865 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH2) = N3.frac (-148652531326109228738955692017524908835535611588911532495540747564447766476691221517213475865) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-148652531326109228738955692017524908835535611588911532495540747564447766476691221517213475865 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642018893054107908034160755482758022243838112780320231363146986360083683595528216772042424783797 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH2)) = N3.frac (642018893054107908034160755482758022243838112780320231363146986360083683595528216772042424783797) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642018893054107908034160755482758022243838112780320231363146986360083683595528216772042424783797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642018893054107908034160755482758022243838112780320231363146986360083683595528216772042424783797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH2)) = q11EdgeS005G025082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E0AtanDown ^ 2) 1 4 q11EdgeS005G025082E0AtanH2 q11EdgeS005G025082E0AtanH1 q11EdgeS005G025082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d65bb47af5d5fdcd : q11EdgeS005G025082E0AtanH0 = N3.frac (194098197513927262792307953114173086357398166430678470942196936394537588026966189855754213903360973689378624757345678273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanH0_exact : hsum (-q11EdgeS005G025082E0AtanDown ^ 2) 0 6 = q11EdgeS005G025082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge8 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (-349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082E0AtanH0 = N3.frac (194098197513927262792307953114173086357398166430678470942196936394537588026966189855754213903360973689378624757345678273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d65bb47af5d5fdcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082E0AtanH1 = N3.frac (642018893054107908034160755482758022243838112780320231363146986360083683595528216772042424783797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fe0f047aabd4aa87
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-349938402350501954025 : Int) * (642018893054107908034160755482758022243838112780320231363146986360083683595528216772042424783797 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-74889021904730765803156499334642474034788694175250237452253501585328862972064037295290200711890588516437978886310975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH1) = N3.frac (-74889021904730765803156499334642474034788694175250237452253501585328862972064037295290200711890588516437978886310975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-74889021904730765803156499334642474034788694175250237452253501585328862972064037295290200711890588516437978886310975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194098197513927262792307953114173086357398166430678470942196936394537588026966189855754213903360973689378624757345678273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH1)) = N3.frac (194098197513927262792307953114173086357398166430678470942196936394537588026966189855754213903360973689378624757345678273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194098197513927262792307953114173086357398166430678470942196936394537588026966189855754213903360973689378624757345678273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194098197513927262792307953114173086357398166430678470942196936394537588026966189855754213903360973689378624757345678273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082E0AtanDown ^ 2)) * q11EdgeS005G025082E0AtanH1)) = q11EdgeS005G025082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082E0AtanDown ^ 2) 0 5 q11EdgeS005G025082E0AtanH1 q11EdgeS005G025082E0AtanH0 q11EdgeS005G025082E0AtanH1_exact hBridge33
theorem q11EdgeS005G025082E0AtanP0_exact : (q11EdgeS005G025082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G025082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe73b7476eea0971 : q11EdgeS005G025082E0AtanP1 = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanP1_exact : (q11EdgeS005G025082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G025082E0AtanP1 = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe73b7476eea0971
  have hBridge2 : q11EdgeS005G025082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge10 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (349938402350501954025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E0AtanP0 * (q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (349938402350501954025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (349938402350501954025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E0AtanP0 * (q11EdgeS005G025082E0AtanDown ^ 2)) = q11EdgeS005G025082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0AtanDown ^ 2) 0 q11EdgeS005G025082E0AtanP0 q11EdgeS005G025082E0AtanP1 q11EdgeS005G025082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49b9ed01eada9e2c : q11EdgeS005G025082E0AtanP2 = N3.frac (122456885439621791501623555875343213700625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanP2_exact : (q11EdgeS005G025082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G025082E0AtanP2 = N3.frac (122456885439621791501623555875343213700625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49b9ed01eada9e2c
  have hBridge2 : q11EdgeS005G025082E0AtanP1 = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe73b7476eea0971
  have hBridge3 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge10 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (349938402350501954025 : Int) * (349938402350501954025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (122456885439621791501623555875343213700625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E0AtanP1 * (q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (122456885439621791501623555875343213700625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122456885439621791501623555875343213700625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (122456885439621791501623555875343213700625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E0AtanP1 * (q11EdgeS005G025082E0AtanDown ^ 2)) = q11EdgeS005G025082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0AtanDown ^ 2) 1 q11EdgeS005G025082E0AtanP1 q11EdgeS005G025082E0AtanP2 q11EdgeS005G025082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba7182809b4c01d4 : q11EdgeS005G025082E0AtanP3 = N3.frac (42852366847559694832858336626865510698217784620842213863765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanP3_exact : (q11EdgeS005G025082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G025082E0AtanP3 = N3.frac (42852366847559694832858336626865510698217784620842213863765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba7182809b4c01d4
  have hBridge2 : q11EdgeS005G025082E0AtanP2 = N3.frac (122456885439621791501623555875343213700625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49b9ed01eada9e2c
  have hBridge3 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge10 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122456885439621791501623555875343213700625 : Int) * (349938402350501954025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (42852366847559694832858336626865510698217784620842213863765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E0AtanP2 * (q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (42852366847559694832858336626865510698217784620842213863765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42852366847559694832858336626865510698217784620842213863765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (42852366847559694832858336626865510698217784620842213863765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E0AtanP2 * (q11EdgeS005G025082E0AtanDown ^ 2)) = q11EdgeS005G025082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0AtanDown ^ 2) 2 q11EdgeS005G025082E0AtanP2 q11EdgeS005G025082E0AtanP3 q11EdgeS005G025082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ea0d9666f8562b82 : q11EdgeS005G025082E0AtanP4 = N3.frac (14995688791572655524083905753332929846375824608802575808240178215488046707125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanP4_exact : (q11EdgeS005G025082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G025082E0AtanP4 = N3.frac (14995688791572655524083905753332929846375824608802575808240178215488046707125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ea0d9666f8562b82
  have hBridge2 : q11EdgeS005G025082E0AtanP3 = N3.frac (42852366847559694832858336626865510698217784620842213863765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba7182809b4c01d4
  have hBridge3 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge10 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42852366847559694832858336626865510698217784620842213863765625 : Int) * (349938402350501954025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14995688791572655524083905753332929846375824608802575808240178215488046707125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E0AtanP3 * (q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (14995688791572655524083905753332929846375824608802575808240178215488046707125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14995688791572655524083905753332929846375824608802575808240178215488046707125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14995688791572655524083905753332929846375824608802575808240178215488046707125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E0AtanP3 * (q11EdgeS005G025082E0AtanDown ^ 2)) = q11EdgeS005G025082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0AtanDown ^ 2) 3 q11EdgeS005G025082E0AtanP3 q11EdgeS005G025082E0AtanP4 q11EdgeS005G025082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fb79cc1af3dc53a2 : q11EdgeS005G025082E0AtanP5 = N3.frac (5247567377868264364391401207189551059015993122569618101725410433164474875835619098816197554753916015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanP5_exact : (q11EdgeS005G025082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G025082E0AtanP5 = N3.frac (5247567377868264364391401207189551059015993122569618101725410433164474875835619098816197554753916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb79cc1af3dc53a2
  have hBridge2 : q11EdgeS005G025082E0AtanP4 = N3.frac (14995688791572655524083905753332929846375824608802575808240178215488046707125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ea0d9666f8562b82
  have hBridge3 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge10 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14995688791572655524083905753332929846375824608802575808240178215488046707125390625 : Int) * (349938402350501954025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5247567377868264364391401207189551059015993122569618101725410433164474875835619098816197554753916015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E0AtanP4 * (q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (5247567377868264364391401207189551059015993122569618101725410433164474875835619098816197554753916015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5247567377868264364391401207189551059015993122569618101725410433164474875835619098816197554753916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5247567377868264364391401207189551059015993122569618101725410433164474875835619098816197554753916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E0AtanP4 * (q11EdgeS005G025082E0AtanDown ^ 2)) = q11EdgeS005G025082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0AtanDown ^ 2) 4 q11EdgeS005G025082E0AtanP4 q11EdgeS005G025082E0AtanP5 q11EdgeS005G025082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1638820d8d1f1f1a : q11EdgeS005G025082E0AtanP6 = N3.frac (1836325344437833218009344839739243161717145850502615975454676043528471722038335070313824012857579681011694022747304931640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanP6_exact : (q11EdgeS005G025082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G025082E0AtanP6 = N3.frac (1836325344437833218009344839739243161717145850502615975454676043528471722038335070313824012857579681011694022747304931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1638820d8d1f1f1a
  have hBridge2 : q11EdgeS005G025082E0AtanP5 = N3.frac (5247567377868264364391401207189551059015993122569618101725410433164474875835619098816197554753916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb79cc1af3dc53a2
  have hBridge3 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18706640595 : Int) * (-18706640595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (349938402350501954025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082E0AtanDown ^ 2) = (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanDown) := pow_two q11EdgeS005G025082E0AtanDown
  have hBridge10 : (q11EdgeS005G025082E0AtanDown ^ 2) = N3.frac (349938402350501954025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5247567377868264364391401207189551059015993122569618101725410433164474875835619098816197554753916015625 : Int) * (349938402350501954025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1836325344437833218009344839739243161717145850502615975454676043528471722038335070313824012857579681011694022747304931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082E0AtanP5 * (q11EdgeS005G025082E0AtanDown ^ 2)) = N3.frac (1836325344437833218009344839739243161717145850502615975454676043528471722038335070313824012857579681011694022747304931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1836325344437833218009344839739243161717145850502615975454676043528471722038335070313824012857579681011694022747304931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1836325344437833218009344839739243161717145850502615975454676043528471722038335070313824012857579681011694022747304931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082E0AtanP5 * (q11EdgeS005G025082E0AtanDown ^ 2)) = q11EdgeS005G025082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082E0AtanDown ^ 2) 5 q11EdgeS005G025082E0AtanP5 q11EdgeS005G025082E0AtanP6 q11EdgeS005G025082E0AtanP5_exact hBridge19
def q11EdgeS005G025082E0AtanSeries : QI := ⟨((-14265937558579058080482049028635219828810146443034242869719014921870511575177142327737185797231240139075425627612289653401088787244697328113430961059114695 : Rat) / (1001 * 2 ^ 507)), ((-14265937558197604181287342740038691861542193664269069863177937264990063057034636463039373021952024497653318348713767961216136863617271391300427978442953017 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G025082E0AtanShifted : QI := ⟨((42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533 : Rat) / (477313995361328125 * 2 ^ 507)), ((42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G025082E0AtanPositive : QI := ⟨((42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533 : Rat) / (477313995361328125 * 2 ^ 507)), ((42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G025082E0AtanValue : QI := ⟨((231958037095 : Rat) / 1099511627776), ((231958037097 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d678ca2a774c5b98 : q11EdgeS005G025082E0AtanSeries.lo = N3.frac (-14265937558579058080482049028635219828810146443034242869719014921870511575177142327737185797231240139075425627612289653401088787244697328113430961059114695) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a98b98e1c93a5b7b : q11EdgeS005G025082E0AtanSeries.hi = N3.frac (-14265937558197604181287342740038691861542193664269069863177937264990063057034636463039373021952024497653318348713767961216136863617271391300427978442953017) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanSeries_exact : atser q11EdgeS005G025082E0AtanRatio = q11EdgeS005G025082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082E0AtanRatio q11EdgeS005G025082E0AtanDown q11EdgeS005G025082E0AtanUp q11EdgeS005G025082E0AtanH0 q11EdgeS005G025082E0AtanP6 q11EdgeS005G025082E0AtanSeries
    q11EdgeS005G025082E0AtanDown_exact q11EdgeS005G025082E0AtanUp_exact q11EdgeS005G025082E0AtanH0_exact q11EdgeS005G025082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E0AtanDown = N3.frac (-18706640595) (549755813888) := by simp only [q11EdgeS005G025082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082E0AtanUp = N3.frac (-37413281189) (1099511627776) := by simp only [q11EdgeS005G025082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082E0AtanH0 = N3.frac (194098197513927262792307953114173086357398166430678470942196936394537588026966189855754213903360973689378624757345678273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d65bb47af5d5fdcd
  have hBridge7 : q11EdgeS005G025082E0AtanP6 = N3.frac (1836325344437833218009344839739243161717145850502615975454676043528471722038335070313824012857579681011694022747304931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1638820d8d1f1f1a
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-18706640595 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-18706640595 : Int) * (194098197513927262792307953114173086357398166430678470942196936394537588026966189855754213903360973689378624757345678273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-3630925221030359812027821009466946927109745218730696137919829108842689780438631681848128972146925797356457102211034689629511292435 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanH0) = N3.frac (-3630925221030359812027821009466946927109745218730696137919829108842689780438631681848128972146925797356457102211034689629511292435) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G025082E0AtanDown) = N3.frac (18706640595) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18706640595) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (18706640595 : Int) * (1836325344437833218009344839739243161717145850502615975454676043528471722038335070313824012857579681011694022747304931640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (34351478233888128329853095268419895343554110474548037160135966458443696153791874972544759668607402014260506075643587861072215576171875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G025082E0AtanDown) * q11EdgeS005G025082E0AtanP6) = N3.frac (34351478233888128329853095268419895343554110474548037160135966458443696153791874972544759668607402014260506075643587861072215576171875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34351478233888128329853095268419895343554110474548037160135966458443696153791874972544759668607402014260506075643587861072215576171875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (34351478233888128329853095268419895343554110474548037160135966458443696153791874972544759668607402014260506075643587861072215576171875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G025082E0AtanDown) * q11EdgeS005G025082E0AtanP6) / (13 : Rat)) = N3.frac (34351478233888128329853095268419895343554110474548037160135966458443696153791874972544759668607402014260506075643587861072215576171875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-3630925221030359812027821009466946927109745218730696137919829108842689780438631681848128972146925797356457102211034689629511292435 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (34351478233888128329853095268419895343554110474548037160135966458443696153791874972544759668607402014260506075643587861072215576171875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-14265937558579058080482049028635219828810146443034242869719014921870511575177142327737185797231240139075425627612289653401088787244697328113430961059114695 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanH0) - (((-q11EdgeS005G025082E0AtanDown) * q11EdgeS005G025082E0AtanP6) / (13 : Rat))) = N3.frac (-14265937558579058080482049028635219828810146443034242869719014921870511575177142327737185797231240139075425627612289653401088787244697328113430961059114695) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-3630925221030359812027821009466946927109745218730696137919829108842689780438631681848128972146925797356457102211034689629511292435 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (34351478233888128329853095268419895343554110474548037160135966458443696153791874972544759668607402014260506075643587861072215576171875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-14265937558579058075191921380616448066012769771697578986811681908790113852516203493136856589547291393303532638646749743204970851595584797508309762328645945 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanH0) + (((-q11EdgeS005G025082E0AtanDown) * q11EdgeS005G025082E0AtanP6) / (13 : Rat))) = N3.frac (-14265937558579058075191921380616448066012769771697578986811681908790113852516203493136856589547291393303532638646749743204970851595584797508309762328645945) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-37413281189 : Int) * 549755813888 - (-18706640595 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G025082E0AtanUp - q11EdgeS005G025082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-14265937558579058075191921380616448066012769771697578986811681908790113852516203493136856589547291393303532638646749743204970851595584797508309762328645945 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-14265937558197604181287342740038691861542193664269069863177937264990063057034636463039373021952024497653318348713767961216136863617271391300427978442953017 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanH0) + (((-q11EdgeS005G025082E0AtanDown) * q11EdgeS005G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G025082E0AtanUp - q11EdgeS005G025082E0AtanDown)) = N3.frac (-14265937558197604181287342740038691861542193664269069863177937264990063057034636463039373021952024497653318348713767961216136863617271391300427978442953017) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G025082E0AtanSeries.lo = N3.frac (-14265937558579058080482049028635219828810146443034242869719014921870511575177142327737185797231240139075425627612289653401088787244697328113430961059114695) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d678ca2a774c5b98
  have hBridge53 : q11EdgeS005G025082E0AtanSeries.hi = N3.frac (-14265937558197604181287342740038691861542193664269069863177937264990063057034636463039373021952024497653318348713767961216136863617271391300427978442953017) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a98b98e1c93a5b7b
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-14265937558579058080482049028635219828810146443034242869719014921870511575177142327737185797231240139075425627612289653401088787244697328113430961059114695 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-14265937558579058080482049028635219828810146443034242869719014921870511575177142327737185797231240139075425627612289653401088787244697328113430961059114695 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanH0) - (((-q11EdgeS005G025082E0AtanDown) * q11EdgeS005G025082E0AtanP6) / (13 : Rat))) = q11EdgeS005G025082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-14265937558197604181287342740038691861542193664269069863177937264990063057034636463039373021952024497653318348713767961216136863617271391300427978442953017 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-14265937558197604181287342740038691861542193664269069863177937264990063057034636463039373021952024497653318348713767961216136863617271391300427978442953017 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G025082E0AtanDown * q11EdgeS005G025082E0AtanH0) + (((-q11EdgeS005G025082E0AtanDown) * q11EdgeS005G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G025082E0AtanUp - q11EdgeS005G025082E0AtanDown)) = q11EdgeS005G025082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7f5380bdea19d1c3 : q11EdgeS005G025082E0AtanShifted.lo = N3.frac (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c92dcc25b6799a8b : q11EdgeS005G025082E0AtanShifted.hi = N3.frac (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanShifted_exact : atanS q11EdgeS005G025082E0AtanReduced = q11EdgeS005G025082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082E0AtanReduced q11EdgeS005G025082E0AtanRatio q11EdgeS005G025082E0AtanIndex q11EdgeS005G025082E0AtanSeries q11EdgeS005G025082E0AtanShifted
    q11EdgeS005G025082E0AtanIndex_exact q11EdgeS005G025082E0AtanRatio_exact q11EdgeS005G025082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082E0AtanSeries.lo = N3.frac (-14265937558579058080482049028635219828810146443034242869719014921870511575177142327737185797231240139075425627612289653401088787244697328113430961059114695) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d678ca2a774c5b98
  have hBridge9 : q11EdgeS005G025082E0AtanSeries.hi = N3.frac (-14265937558197604181287342740038691861542193664269069863177937264990063057034636463039373021952024497653318348713767961216136863617271391300427978442953017) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a98b98e1c93a5b7b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-14265937558579058080482049028635219828810146443034242869719014921870511575177142327737185797231240139075425627612289653401088787244697328113430961059114695 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G025082E0AtanSeries.lo) = N3.frac (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-14265937558197604181287342740038691861542193664269069863177937264990063057034636463039373021952024497653318348713767961216136863617271391300427978442953017 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G025082E0AtanSeries.hi) = N3.frac (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082E0AtanShifted.lo = N3.frac (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f5380bdea19d1c3
  have hBridge21 : q11EdgeS005G025082E0AtanShifted.hi = N3.frac (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c92dcc25b6799a8b
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G025082E0AtanSeries.lo) = q11EdgeS005G025082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G025082E0AtanSeries.hi) = q11EdgeS005G025082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_74eb14e1d531a5f6 : q11EdgeS005G025082E0AtanPositive.lo = N3.frac (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c122c66a69821b99 : q11EdgeS005G025082E0AtanPositive.hi = N3.frac (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082E0AtanPositive_exact : atanP q11EdgeS005G025082E0AtanMagnitude = q11EdgeS005G025082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082E0AtanMagnitude q11EdgeS005G025082E0AtanReduced q11EdgeS005G025082E0AtanShifted q11EdgeS005G025082E0AtanPositive
    q11EdgeS005G025082E0AtanReduced_exact q11EdgeS005G025082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E0AtanMagnitude = N3.frac (6596613148117452733081) (30803548413650000000000) := by simp only [q11EdgeS005G025082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (6596613148117452733081 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082E0AtanShifted.lo = N3.frac (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f5380bdea19d1c3
  have hBridge10 : q11EdgeS005G025082E0AtanShifted.hi = N3.frac (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c92dcc25b6799a8b
  have hBridge11 : q11EdgeS005G025082E0AtanPositive.lo = N3.frac (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74eb14e1d531a5f6
  have hBridge12 : q11EdgeS005G025082E0AtanPositive.hi = N3.frac (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c122c66a69821b99
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G025082E0AtanShifted.lo = q11EdgeS005G025082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G025082E0AtanShifted.hi = q11EdgeS005G025082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G025082E0AtanValue_exact : atanI q11EdgeS005G025082E0AtanArgument = q11EdgeS005G025082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082E0AtanArgument q11EdgeS005G025082E0AtanMagnitude q11EdgeS005G025082E0AtanPositive q11EdgeS005G025082E0AtanValue
    q11EdgeS005G025082E0AtanMagnitude_exact q11EdgeS005G025082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E0AtanArgument = N3.frac (6596613148117452733081) (30803548413650000000000) := by simp only [q11EdgeS005G025082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 30803548413650000000000 ≤ (6596613148117452733081 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G025082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082E0AtanPositive.lo = N3.frac (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74eb14e1d531a5f6
  have hBridge10 : q11EdgeS005G025082E0AtanPositive.hi = N3.frac (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c122c66a69821b99
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (231958037095 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188420404475950096053430750136379157723157788827478480929513185400607477173451831968386454819425221022848655331618007086615648819513894317664014723526743756999717036228608 rfl
  have hInt13 : (42191169964175143290687097349022286775658413622276528639421484875311973039835031197123339977876723191402028917031368291302333248769668770778608745909122577215027143899533 : Int) * 1099511627776 < ((231958037095 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11571294651493630257799894793090248488320402584210230879127846060832337902297632719000835367234328617534497183743786802558330294404030392198159111737256243000282963771391 rfl
  have hBridge14 : (rdn q11EdgeS005G025082E0AtanPositive.lo) = N3.frac (231958037095) 1099511627776 := root129_rdn_cert (231958037095 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((231958037097 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188420407689286937676503940890490670777264997740347394759789464366512683937651870107776012165859113240949068378585798225201388954701860396877861792735486305441712057614335 rfl
  have hInt17 : (42191169964357034684364585805850195147731612282991358205848479905253179079662538300814753684375199183680258887809637385712185058154595552609177517228313596884690456413811 : Int) * 1099511627776 ≤ (231958037097 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11571291438156788634726704038978735434213193671341317048851567094927131138097594579611278020800436399434084136775995663972590159216064312984312042528513694558287942385664 rfl
  have hBridge18 : (rup q11EdgeS005G025082E0AtanPositive.hi) = N3.frac (231958037097) 1099511627776 := root129_rup_cert (231958037097 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G025082E0AtanValue.lo = N3.frac (231958037095) (1099511627776) := by simp only [q11EdgeS005G025082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G025082E0AtanValue.hi = N3.frac (231958037097) (1099511627776) := by simp only [q11EdgeS005G025082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (231958037095 : Int) * 1099511627776 = (231958037095 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G025082E0AtanPositive.lo) = q11EdgeS005G025082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (231958037097 : Int) * 1099511627776 = (231958037097 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G025082E0AtanPositive.hi) = q11EdgeS005G025082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G025082E0 : EV := ⟨⟨((-49830074581 : Rat) / 1099511627776), ((-49830074579 : Rat) / 1099511627776)⟩, ⟨((-589533446141 : Rat) / 2199023255552), ((-589533446139 : Rat) / 2199023255552)⟩, ⟨((231958037095 : Rat) / 1099511627776), ((231958037097 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G025082E0AtU_exact : edge q11EdgeS005G025082E0U q11EdgeS005G025082Y = q11EdgeS005G025082E0 := by
  refine q11Edge082_exact q11EdgeS005G025082E0U q11EdgeS005G025082Y q11EdgeS005G025082E0LogArgument q11EdgeS005G025082E0AtanArgument q11EdgeS005G025082E0LogValue q11EdgeS005G025082E0AtanValue q11EdgeS005G025082E0
    q11EdgeS005G025082E0LogArgument_exact q11EdgeS005G025082E0AtanArgument_exact q11EdgeS005G025082E0LogValue_exact q11EdgeS005G025082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082E0U = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (41187662129710700845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 41187662129710700845000 ≤ (6596613148117452733081 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G025082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082E0LogValue.lo = N3.frac (-589533446141) (1099511627776) := by simp only [q11EdgeS005G025082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082E0LogValue.hi = N3.frac (-589533446139) (1099511627776) := by simp only [q11EdgeS005G025082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-589533446141 : Int) * (2199023255552 : Int) = (-589533446141 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.lo) = N3.frac (-589533446141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-589533446139 : Int) * (2199023255552 : Int) = (-589533446139 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.hi) = N3.frac (-589533446139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082E0AtanValue.lo = N3.frac (231958037095) (1099511627776) := by simp only [q11EdgeS005G025082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082E0AtanValue.hi = N3.frac (231958037097) (1099511627776) := by simp only [q11EdgeS005G025082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-589533446141 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2788556701693 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.lo) - (1 : Rat)) = N3.frac (-2788556701693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6596613148117452733081 : Int) * (-2788556701693 : Int) * (90572626865052247076103457341440000 : Int) = (-18395029802659081265529181669806133 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.lo) - (1 : Rat))) = N3.frac (-18395029802659081265529181669806133) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (231958037095 : Int) * (70759864738322068028205826048 : Int) = (11164266602486023600541796875 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082E0AtanValue.lo) = N3.frac (11164266602486023600541796875) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-18395029802659081265529181669806133 : Int) * 70759864738322068028205826048 + (11164266602486023600541796875 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (-4104768551476971056835681669806133 : Int) * 90572626865052247076103457341440000 * 70759864738322068028205826048 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E0AtanValue.lo)) = N3.frac (-4104768551476971056835681669806133) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-589533446139 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2788556701691 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.hi) - (1 : Rat)) = N3.frac (-2788556701691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (6596613148117452733081 : Int) * (-2788556701691 : Int) * (90572626865052247076103457341440000 : Int) = (-18395029802645888039232946764339971 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.hi) - (1 : Rat))) = N3.frac (-18395029802645888039232946764339971) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (231958037097 : Int) * (70759864738322068028205826048 : Int) = (11164266602582284689334453125 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082E0AtanValue.hi) = N3.frac (11164266602582284689334453125) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-18395029802645888039232946764339971 : Int) * 70759864738322068028205826048 + (11164266602582284689334453125 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (-4104768551340563636884846764339971 : Int) * 90572626865052247076103457341440000 * 70759864738322068028205826048 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E0AtanValue.hi)) = N3.frac (-4104768551340563636884846764339971) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt79 : (-49830074581 : Int) * 90572626865052247076103457341440000 ≤ (-4104768551476971056835681669806133 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-4104768551476971056835681669806133 : Int) * 1099511627776 < ((-49830074581 : Int)+1) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E0AtanValue.lo))) = N3.frac (-49830074581) 1099511627776 := root129_rdn_cert (-49830074581 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt83 : ((-49830074579 : Int)-1) * 90572626865052247076103457341440000 < (-4104768551340563636884846764339971 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-4104768551340563636884846764339971 : Int) * 1099511627776 ≤ (-49830074579 : Int) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E0AtanValue.hi))) = N3.frac (-49830074579) 1099511627776 := root129_rup_cert (-49830074579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082E0.g.lo = N3.frac (-49830074581) (1099511627776) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-49830074581 : Int) * 1099511627776 = (-49830074581 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E0AtanValue.lo))) = q11EdgeS005G025082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082E0.g.hi = N3.frac (-49830074579) (1099511627776) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-49830074579 : Int) * 1099511627776 = (-49830074579 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082E0AtanValue.hi))) = q11EdgeS005G025082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082E0.l.lo = N3.frac (-589533446141) (2199023255552) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-589533446141 : Int) * 2199023255552 = (-589533446141 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.lo) = q11EdgeS005G025082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082E0.l.hi = N3.frac (-589533446139) (2199023255552) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-589533446139 : Int) * 2199023255552 = (-589533446139 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082E0LogValue.hi) = q11EdgeS005G025082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082E0.a.lo = N3.frac (231958037095) (1099511627776) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (231958037095 : Int) * 1099511627776 = (231958037095 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082E0AtanValue.lo = q11EdgeS005G025082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082E0.a.hi = N3.frac (231958037097) (1099511627776) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (231958037097 : Int) * 1099511627776 = (231958037097 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082E0AtanValue.hi = q11EdgeS005G025082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082E0_exact : edge (q11EdgeS005G025082X) q11EdgeS005G025082Y = q11EdgeS005G025082E0 := by
  rw [q11EdgeS005G025082E0U_exact]
  exact q11EdgeS005G025082E0AtU_exact

end Li2Lean.P0.Q11Data
end
