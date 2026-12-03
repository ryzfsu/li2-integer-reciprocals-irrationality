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

def q11EdgeS005G025082F00U : Rat := ((27190444212972803155581 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082F00LogArgument : Rat := ((1688178851370865632313434319873852351291447561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082F00AtanArgument : Rat := ((27190444212972803155581 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082F00U_exact : q11EdgeS005G025082X + frequencyEdge 0 = q11EdgeS005G025082F00U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 2 + (1 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (27190444212972803155581 : Int) * 41187662129710700845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X + frequencyEdge 0) = N3.frac (27190444212972803155581) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082F00U = N3.frac (27190444212972803155581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (27190444212972803155581 : Int) * 41187662129710700845000 = (27190444212972803155581 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X + frequencyEdge 0) = q11EdgeS005G025082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082F00LogArgument_exact : q11EdgeS005G025082F00U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082F00LogArgument := by
  have hBridge1 : q11EdgeS005G025082F00U = N3.frac (27190444212972803155581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27190444212972803155581 : Int) * (27190444212972803155581 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (739320256498786200807111819873852351291447561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F00U * q11EdgeS005G025082F00U) = N3.frac (739320256498786200807111819873852351291447561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00U ^ 2) = (q11EdgeS005G025082F00U * q11EdgeS005G025082F00U) := pow_two q11EdgeS005G025082F00U
  have hBridge8 : (q11EdgeS005G025082F00U ^ 2) = N3.frac (739320256498786200807111819873852351291447561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((739320256498786200807111819873852351291447561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (1688178851370865632313434319873852351291447561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082F00U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (1688178851370865632313434319873852351291447561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082F00LogArgument = N3.frac (1688178851370865632313434319873852351291447561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1688178851370865632313434319873852351291447561 : Int) * 1696423511711205025198814693701083714025000000 = (1688178851370865632313434319873852351291447561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082F00U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082F00AtanArgument_exact : q11EdgeS005G025082F00U / q11EdgeS005G025082Y = q11EdgeS005G025082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G025082F00U = N3.frac (27190444212972803155581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (27190444212972803155581 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (27190444212972803155581 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F00U / q11EdgeS005G025082Y) = N3.frac (27190444212972803155581) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082F00AtanArgument = N3.frac (27190444212972803155581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27190444212972803155581 : Int) * 30803548413650000000000 = (27190444212972803155581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F00U / q11EdgeS005G025082Y) = q11EdgeS005G025082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082F00LogK : Int := 0
def q11EdgeS005G025082F00LogDown : Rat := ((1094167973995 : Rat) / 1099511627776)
def q11EdgeS005G025082F00LogUp : Rat := ((273541993499 : Rat) / 274877906944)
def q11EdgeS005G025082F00LogY : Rat := ((-5343653781 : Rat) / 2193679601771)
theorem q11EdgeS005G025082F00LogK_exact : logRed q11EdgeS005G025082F00LogArgument = q11EdgeS005G025082F00LogK := by
  have hBridge1 : q11EdgeS005G025082F00LogArgument = N3.frac (1688178851370865632313434319873852351291447561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-654632338071907385406404731172585050623349959 : Int) * 1688178851370865632313434319873852351291447561 + (651450808673177904610791875090478775782786088 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082F00LogArgument.num = (1688178851370865632313434319873852351291447561 : Int) ∧ q11EdgeS005G025082F00LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (-654632338071907385406404731172585050623349959) (651450808673177904610791875090478775782786088) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1688178851370865632313434319873852351291447561 := by decide +kernel
  have hInt6 : (1688178851370865632313434319873852351291447561 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1688178851370865632313434319873852351291447561 = 150 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1688178851370865632313434319873852351291447561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (1688178851370865632313434319873852351291447561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F00LogArgument / pow2z (0 : Int)) = N3.frac (1688178851370865632313434319873852351291447561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1688178851370865632313434319873852351291447561 : Int) * 3 ≤ (4 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G025082F00LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1696423511711205025198814693701083714025000000 ≤ (1688178851370865632313434319873852351291447561 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082F00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 150 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082F00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1688178851370865632313434319873852351291447561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G025082F00LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G025082F00LogDown_exact : rdn (q11EdgeS005G025082F00LogArgument / pow2z q11EdgeS005G025082F00LogK) = q11EdgeS005G025082F00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F00LogArgument = N3.frac (1688178851370865632313434319873852351291447561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1688178851370865632313434319873852351291447561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (1688178851370865632313434319873852351291447561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F00LogArgument / pow2z q11EdgeS005G025082F00LogK) = N3.frac (1688178851370865632313434319873852351291447561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1696423511711205025198814693701083714025000000 : Nat) := by decide +kernel
  have hInt17 : (1094167973995 : Int) * 1696423511711205025198814693701083714025000000 ≤ (1688178851370865632313434319873852351291447561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1688178851370865632313434319873852351291447561 : Int) * 1099511627776 < ((1094167973995 : Int)+1) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082F00LogArgument / pow2z q11EdgeS005G025082F00LogK)) = N3.frac (1094167973995) 1099511627776 := root129_rdn_cert (1094167973995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F00LogDown = N3.frac (1094167973995) (1099511627776) := by simp only [q11EdgeS005G025082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1094167973995 : Int) * 1099511627776 = (1094167973995 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082F00LogArgument / pow2z q11EdgeS005G025082F00LogK)) = q11EdgeS005G025082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F00LogUp_exact : rup (q11EdgeS005G025082F00LogArgument / pow2z q11EdgeS005G025082F00LogK) = q11EdgeS005G025082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F00LogArgument = N3.frac (1688178851370865632313434319873852351291447561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1688178851370865632313434319873852351291447561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (1688178851370865632313434319873852351291447561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F00LogArgument / pow2z q11EdgeS005G025082F00LogK) = N3.frac (1688178851370865632313434319873852351291447561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1696423511711205025198814693701083714025000000 : Nat) := by decide +kernel
  have hInt17 : ((1094167973996 : Int)-1) * 1696423511711205025198814693701083714025000000 < (1688178851370865632313434319873852351291447561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1688178851370865632313434319873852351291447561 : Int) * 1099511627776 ≤ (1094167973996 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082F00LogArgument / pow2z q11EdgeS005G025082F00LogK)) = N3.frac (1094167973996) 1099511627776 := root129_rup_cert (1094167973996 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F00LogUp = N3.frac (273541993499) (274877906944) := by simp only [q11EdgeS005G025082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1094167973996 : Int) * 274877906944 = (273541993499 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082F00LogArgument / pow2z q11EdgeS005G025082F00LogK)) = q11EdgeS005G025082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F00LogY_exact : logCoordinate q11EdgeS005G025082F00LogDown = q11EdgeS005G025082F00LogY := by
  have hBridge1 : q11EdgeS005G025082F00LogDown = N3.frac (1094167973995) (1099511627776) := by simp only [q11EdgeS005G025082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1094167973995 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-5343653781 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082F00LogDown - (1 : Rat)) = N3.frac (-5343653781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1094167973995 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2193679601771 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F00LogDown + (1 : Rat)) = N3.frac (2193679601771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-5343653781 : Int) * 1099511627776 * (2193679601771 : Int) = (-5343653781 : Int) * 1099511627776 * (2193679601771 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082F00LogDown - (1 : Rat)) / (q11EdgeS005G025082F00LogDown + (1 : Rat))) = N3.frac (-5343653781) (2193679601771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082F00LogDown = ((q11EdgeS005G025082F00LogDown - (1 : Rat)) / (q11EdgeS005G025082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082F00LogDown = N3.frac (-5343653781) (2193679601771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-5343653781 : Int) * 2193679601771 = (-5343653781 : Int) * 2193679601771 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082F00LogDown = q11EdgeS005G025082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082F00LogH0 : Rat := ((141936966014265727146280502849740169571338179731253098266001779176413047594468382696058448787249243125098348502741771773303156 : Rat) / 141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055)
def q11EdgeS005G025082F00LogH1 : Rat := ((29495095797343732769687220856657422795321953252324532352258826850442116640813574878342644364564887223 : Rat) / 88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565)
def q11EdgeS005G025082F00LogH2 : Rat := ((1225839770865411349951964846201409050100436426027001155398565325527810683296 : Rat) / 6129172876305663269194896647808515219809012006202950526036432518616473776655)
def q11EdgeS005G025082F00LogH3 : Rat := ((36390618515367561321296626761593279711079397722113 : Rat) / 254733153970311857645726947412152866704339610011291)
def q11EdgeS005G025082F00LogH4 : Rat := ((52934789139209485370064500 : Rat) / 476410789327391141487307659)
def q11EdgeS005G025082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F00LogP1 : Rat := ((28554635731195595961 : Rat) / 4812230195226173146336441)
def q11EdgeS005G025082F00LogP2 : Rat := ((815367221741272247194658022761959513521 : Rat) / 23157559451846532513247904310195715154939964546481)
def q11EdgeS005G025082F00LogP3 : Rat := ((23282514003979015082447630727637129122390609564141232488681 : Rat) / 111439506841921150348998120869245731269254763749144555018844227611208614121)
def q11EdgeS005G025082F00LogP4 : Rat := ((664823706290081025948551260590565535004820885529072651446742531169158981817441 : Rat) / 536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361)
def q11EdgeS005G025082F00LogP5 : Rat := ((18983798758576633946163030136382727607718762808536265853033993082778791913127484202194734898955801 : Rat) / 2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201)
def q11EdgeS005G025082F00LogP6 : Rat := ((542075458345478948742428794392429016980804076561976551165626363561997800974297378712795004553836587306027028793119761 : Rat) / 12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641)
theorem q11EdgeS005G025082F00LogH6_exact : hsum (q11EdgeS005G025082F00LogY ^ 2) 6 0 = q11EdgeS005G025082F00LogH6 := by
  have hBridge1 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge8 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082F00LogH5_exact : hsum (q11EdgeS005G025082F00LogY ^ 2) 5 1 = q11EdgeS005G025082F00LogH5 := by
  have hBridge1 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge8 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28554635731195595961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4812230195226173146336441 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH6)) = q11EdgeS005G025082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 5 0 q11EdgeS005G025082F00LogH6 q11EdgeS005G025082F00LogH5 q11EdgeS005G025082F00LogH6_exact hBridge32
theorem q11EdgeS005G025082F00LogH4_exact : hsum (q11EdgeS005G025082F00LogY ^ 2) 4 2 = q11EdgeS005G025082F00LogH4 := by
  have hBridge1 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge8 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F00LogH4 = N3.frac (52934789139209485370064500) (476410789327391141487307659) := by simp only [q11EdgeS005G025082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52934532147487904609700851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28554635731195595961 : Int) * (1 : Int) * (52934532147487904609700851 : Int) = (28554635731195595961 : Int) * 4812230195226173146336441 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH5) = N3.frac (28554635731195595961) (52934532147487904609700851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52934532147487904609700851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (476410789327391141487307659 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52934532147487904609700851 + (28554635731195595961 : Int) * 9) * (476410789327391141487307659 : Int) = (52934789139209485370064500 : Int) * 9 * 52934532147487904609700851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH5)) = N3.frac (52934789139209485370064500) (476410789327391141487307659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (476410789327391141487307659 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (476410789327391141487307659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52934789139209485370064500 : Int) * 476410789327391141487307659 = (52934789139209485370064500 : Int) * 476410789327391141487307659 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH5)) = q11EdgeS005G025082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 4 1 q11EdgeS005G025082F00LogH5 q11EdgeS005G025082F00LogH4 q11EdgeS005G025082F00LogH5_exact hBridge32
theorem q11EdgeS005G025082F00LogH3_exact : hsum (q11EdgeS005G025082F00LogY ^ 2) 3 3 = q11EdgeS005G025082F00LogH3 := by
  have hBridge1 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge8 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F00LogH3 = N3.frac (36390618515367561321296626761593279711079397722113) (254733153970311857645726947412152866704339610011291) := by simp only [q11EdgeS005G025082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F00LogH4 = N3.frac (52934789139209485370064500) (476410789327391141487307659) := by simp only [q11EdgeS005G025082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (476410789327391141487307659 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (254733153970311857645726947412152866704339610011291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28554635731195595961 : Int) * (52934789139209485370064500 : Int) * (254733153970311857645726947412152866704339610011291 : Int) = (167948180153086192777131285727324745167720500 : Int) * 4812230195226173146336441 * 476410789327391141487307659 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH4) = N3.frac (167948180153086192777131285727324745167720500) (254733153970311857645726947412152866704339610011291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (254733153970311857645726947412152866704339610011291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (254733153970311857645726947412152866704339610011291 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 254733153970311857645726947412152866704339610011291 + (167948180153086192777131285727324745167720500 : Int) * 7) * (254733153970311857645726947412152866704339610011291 : Int) = (36390618515367561321296626761593279711079397722113 : Int) * 7 * 254733153970311857645726947412152866704339610011291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH4)) = N3.frac (36390618515367561321296626761593279711079397722113) (254733153970311857645726947412152866704339610011291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (254733153970311857645726947412152866704339610011291 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (254733153970311857645726947412152866704339610011291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36390618515367561321296626761593279711079397722113 : Int) * 254733153970311857645726947412152866704339610011291 = (36390618515367561321296626761593279711079397722113 : Int) * 254733153970311857645726947412152866704339610011291 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH4)) = q11EdgeS005G025082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 3 2 q11EdgeS005G025082F00LogH4 q11EdgeS005G025082F00LogH3 q11EdgeS005G025082F00LogH4_exact hBridge32
theorem q11EdgeS005G025082F00LogH2_exact : hsum (q11EdgeS005G025082F00LogY ^ 2) 2 4 = q11EdgeS005G025082F00LogH2 := by
  have hBridge1 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge8 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F00LogH2 = N3.frac (1225839770865411349951964846201409050100436426027001155398565325527810683296) (6129172876305663269194896647808515219809012006202950526036432518616473776655) := by simp only [q11EdgeS005G025082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F00LogH3 = N3.frac (36390618515367561321296626761593279711079397722113) (254733153970311857645726947412152866704339610011291) := by simp only [q11EdgeS005G025082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (254733153970311857645726947412152866704339610011291 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1225834575261132653838979329561703043961802401240590105207286503723294755331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28554635731195595961 : Int) * (36390618515367561321296626761593279711079397722113 : Int) * (1225834575261132653838979329561703043961802401240590105207286503723294755331 : Int) = (1039120855739222597103327941201227726804957282210038255764360903185593 : Int) * 4812230195226173146336441 * 254733153970311857645726947412152866704339610011291 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH3) = N3.frac (1039120855739222597103327941201227726804957282210038255764360903185593) (1225834575261132653838979329561703043961802401240590105207286503723294755331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1225834575261132653838979329561703043961802401240590105207286503723294755331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6129172876305663269194896647808515219809012006202950526036432518616473776655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1225834575261132653838979329561703043961802401240590105207286503723294755331 + (1039120855739222597103327941201227726804957282210038255764360903185593 : Int) * 5) * (6129172876305663269194896647808515219809012006202950526036432518616473776655 : Int) = (1225839770865411349951964846201409050100436426027001155398565325527810683296 : Int) * 5 * 1225834575261132653838979329561703043961802401240590105207286503723294755331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH3)) = N3.frac (1225839770865411349951964846201409050100436426027001155398565325527810683296) (6129172876305663269194896647808515219809012006202950526036432518616473776655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6129172876305663269194896647808515219809012006202950526036432518616473776655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6129172876305663269194896647808515219809012006202950526036432518616473776655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1225839770865411349951964846201409050100436426027001155398565325527810683296 : Int) * 6129172876305663269194896647808515219809012006202950526036432518616473776655 = (1225839770865411349951964846201409050100436426027001155398565325527810683296 : Int) * 6129172876305663269194896647808515219809012006202950526036432518616473776655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH3)) = q11EdgeS005G025082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 2 3 q11EdgeS005G025082F00LogH3 q11EdgeS005G025082F00LogH2 q11EdgeS005G025082F00LogH3_exact hBridge32
theorem q11EdgeS005G025082F00LogH1_exact : hsum (q11EdgeS005G025082F00LogY ^ 2) 1 5 = q11EdgeS005G025082F00LogH1 := by
  have hBridge1 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge8 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F00LogH1 = N3.frac (29495095797343732769687220856657422795321953252324532352258826850442116640813574878342644364564887223) (88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565) := by simp only [q11EdgeS005G025082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F00LogH2 = N3.frac (1225839770865411349951964846201409050100436426027001155398565325527810683296) (6129172876305663269194896647808515219809012006202950526036432518616473776655) := by simp only [q11EdgeS005G025082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6129172876305663269194896647808515219809012006202950526036432518616473776655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29494990787119367147396120759376025836812895825305796253146110879501036463727291932213407760521584855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28554635731195595961 : Int) * (1225839770865411349951964846201409050100436426027001155398565325527810683296 : Int) * (29494990787119367147396120759376025836812895825305796253146110879501036463727291932213407760521584855 : Int) = (35003408121874097033365760465652836352475672912033037571990313693392362094315376412201347767456 : Int) * 4812230195226173146336441 * 6129172876305663269194896647808515219809012006202950526036432518616473776655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH2) = N3.frac (35003408121874097033365760465652836352475672912033037571990313693392362094315376412201347767456) (29494990787119367147396120759376025836812895825305796253146110879501036463727291932213407760521584855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29494990787119367147396120759376025836812895825305796253146110879501036463727291932213407760521584855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29494990787119367147396120759376025836812895825305796253146110879501036463727291932213407760521584855 + (35003408121874097033365760465652836352475672912033037571990313693392362094315376412201347767456 : Int) * 3) * (88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565 : Int) = (29495095797343732769687220856657422795321953252324532352258826850442116640813574878342644364564887223 : Int) * 3 * 29494990787119367147396120759376025836812895825305796253146110879501036463727291932213407760521584855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH2)) = N3.frac (29495095797343732769687220856657422795321953252324532352258826850442116640813574878342644364564887223) (88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29495095797343732769687220856657422795321953252324532352258826850442116640813574878342644364564887223 : Int) * 88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565 = (29495095797343732769687220856657422795321953252324532352258826850442116640813574878342644364564887223 : Int) * 88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH2)) = q11EdgeS005G025082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 1 4 q11EdgeS005G025082F00LogH2 q11EdgeS005G025082F00LogH1 q11EdgeS005G025082F00LogH2_exact hBridge32
theorem q11EdgeS005G025082F00LogH0_exact : hsum (q11EdgeS005G025082F00LogY ^ 2) 0 6 = q11EdgeS005G025082F00LogH0 := by
  have hBridge1 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge8 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F00LogH0 = N3.frac (141936966014265727146280502849740169571338179731253098266001779176413047594468382696058448787249243125098348502741771773303156) (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055) := by simp only [q11EdgeS005G025082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F00LogH1 = N3.frac (29495095797343732769687220856657422795321953252324532352258826850442116640813574878342644364564887223) (88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565) := by simp only [q11EdgeS005G025082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (28554635731195595961 : Int) * (29495095797343732769687220856657422795321953252324532352258826850442116640813574878342644364564887223 : Int) * (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 : Int) = (280740572116622802747164939675337545936850432615657351354820289377697437579196609070066957944535068859209822825413102101 : Int) * 4812230195226173146336441 * 88484972361358101442188362278128077510438687475917388759438332638503109391181875796640223281564754565 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH1) = N3.frac (280740572116622802747164939675337545936850432615657351354820289377697437579196609070066957944535068859209822825413102101) (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 + (280740572116622802747164939675337545936850432615657351354820289377697437579196609070066957944535068859209822825413102101 : Int) * 1) * (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 : Int) = (141936966014265727146280502849740169571338179731253098266001779176413047594468382696058448787249243125098348502741771773303156 : Int) * 1 * 141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH1)) = N3.frac (141936966014265727146280502849740169571338179731253098266001779176413047594468382696058448787249243125098348502741771773303156) (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (141936966014265727146280502849740169571338179731253098266001779176413047594468382696058448787249243125098348502741771773303156 : Int) * 141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 = (141936966014265727146280502849740169571338179731253098266001779176413047594468382696058448787249243125098348502741771773303156 : Int) * 141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F00LogY ^ 2) * q11EdgeS005G025082F00LogH1)) = q11EdgeS005G025082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 0 5 q11EdgeS005G025082F00LogH1 q11EdgeS005G025082F00LogH0 q11EdgeS005G025082F00LogH1_exact hBridge32
theorem q11EdgeS005G025082F00LogP0_exact : (q11EdgeS005G025082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F00LogP0 := by
  have hBridge1 : q11EdgeS005G025082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082F00LogP1_exact : (q11EdgeS005G025082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F00LogP1 := by
  have hBridge1 : q11EdgeS005G025082F00LogP1 = N3.frac (28554635731195595961) (4812230195226173146336441) := by simp only [q11EdgeS005G025082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge10 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28554635731195595961 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 1 * 4812230195226173146336441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F00LogP0 * (q11EdgeS005G025082F00LogY ^ 2)) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28554635731195595961 : Int) * 4812230195226173146336441 = (28554635731195595961 : Int) * 4812230195226173146336441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F00LogP0 * (q11EdgeS005G025082F00LogY ^ 2)) = q11EdgeS005G025082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 0 q11EdgeS005G025082F00LogP0 q11EdgeS005G025082F00LogP1 q11EdgeS005G025082F00LogP0_exact hBridge19
theorem q11EdgeS005G025082F00LogP2_exact : (q11EdgeS005G025082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F00LogP2 := by
  have hBridge1 : q11EdgeS005G025082F00LogP2 = N3.frac (815367221741272247194658022761959513521) (23157559451846532513247904310195715154939964546481) := by simp only [q11EdgeS005G025082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F00LogP1 = N3.frac (28554635731195595961) (4812230195226173146336441) := by simp only [q11EdgeS005G025082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge10 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge9.trans hBridge8
  have hInt11 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23157559451846532513247904310195715154939964546481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28554635731195595961 : Int) * (28554635731195595961 : Int) * (23157559451846532513247904310195715154939964546481 : Int) = (815367221741272247194658022761959513521 : Int) * 4812230195226173146336441 * 4812230195226173146336441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F00LogP1 * (q11EdgeS005G025082F00LogY ^ 2)) = N3.frac (815367221741272247194658022761959513521) (23157559451846532513247904310195715154939964546481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23157559451846532513247904310195715154939964546481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23157559451846532513247904310195715154939964546481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (815367221741272247194658022761959513521 : Int) * 23157559451846532513247904310195715154939964546481 = (815367221741272247194658022761959513521 : Int) * 23157559451846532513247904310195715154939964546481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F00LogP1 * (q11EdgeS005G025082F00LogY ^ 2)) = q11EdgeS005G025082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 1 q11EdgeS005G025082F00LogP1 q11EdgeS005G025082F00LogP2 q11EdgeS005G025082F00LogP1_exact hBridge19
theorem q11EdgeS005G025082F00LogP3_exact : (q11EdgeS005G025082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F00LogP3 := by
  have hBridge1 : q11EdgeS005G025082F00LogP3 = N3.frac (23282514003979015082447630727637129122390609564141232488681) (111439506841921150348998120869245731269254763749144555018844227611208614121) := by simp only [q11EdgeS005G025082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F00LogP2 = N3.frac (815367221741272247194658022761959513521) (23157559451846532513247904310195715154939964546481) := by simp only [q11EdgeS005G025082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge10 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge9.trans hBridge8
  have hInt11 : (23157559451846532513247904310195715154939964546481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (111439506841921150348998120869245731269254763749144555018844227611208614121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (815367221741272247194658022761959513521 : Int) * (28554635731195595961 : Int) * (111439506841921150348998120869245731269254763749144555018844227611208614121 : Int) = (23282514003979015082447630727637129122390609564141232488681 : Int) * 23157559451846532513247904310195715154939964546481 * 4812230195226173146336441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F00LogP2 * (q11EdgeS005G025082F00LogY ^ 2)) = N3.frac (23282514003979015082447630727637129122390609564141232488681) (111439506841921150348998120869245731269254763749144555018844227611208614121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111439506841921150348998120869245731269254763749144555018844227611208614121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (111439506841921150348998120869245731269254763749144555018844227611208614121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23282514003979015082447630727637129122390609564141232488681 : Int) * 111439506841921150348998120869245731269254763749144555018844227611208614121 = (23282514003979015082447630727637129122390609564141232488681 : Int) * 111439506841921150348998120869245731269254763749144555018844227611208614121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F00LogP2 * (q11EdgeS005G025082F00LogY ^ 2)) = q11EdgeS005G025082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 2 q11EdgeS005G025082F00LogP2 q11EdgeS005G025082F00LogP3 q11EdgeS005G025082F00LogP2_exact hBridge19
theorem q11EdgeS005G025082F00LogP4_exact : (q11EdgeS005G025082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F00LogP4 := by
  have hBridge1 : q11EdgeS005G025082F00LogP4 = N3.frac (664823706290081025948551260590565535004820885529072651446742531169158981817441) (536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361) := by simp only [q11EdgeS005G025082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F00LogP3 = N3.frac (23282514003979015082447630727637129122390609564141232488681) (111439506841921150348998120869245731269254763749144555018844227611208614121) := by simp only [q11EdgeS005G025082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge10 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge9.trans hBridge8
  have hInt11 : (111439506841921150348998120869245731269254763749144555018844227611208614121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23282514003979015082447630727637129122390609564141232488681 : Int) * (28554635731195595961 : Int) * (536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361 : Int) = (664823706290081025948551260590565535004820885529072651446742531169158981817441 : Int) * 111439506841921150348998120869245731269254763749144555018844227611208614121 * 4812230195226173146336441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F00LogP3 * (q11EdgeS005G025082F00LogY ^ 2)) = N3.frac (664823706290081025948551260590565535004820885529072651446742531169158981817441) (536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (664823706290081025948551260590565535004820885529072651446742531169158981817441 : Int) * 536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361 = (664823706290081025948551260590565535004820885529072651446742531169158981817441 : Int) * 536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F00LogP3 * (q11EdgeS005G025082F00LogY ^ 2)) = q11EdgeS005G025082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 3 q11EdgeS005G025082F00LogP3 q11EdgeS005G025082F00LogP4 q11EdgeS005G025082F00LogP3_exact hBridge19
theorem q11EdgeS005G025082F00LogP5_exact : (q11EdgeS005G025082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F00LogP5 := by
  have hBridge1 : q11EdgeS005G025082F00LogP5 = N3.frac (18983798758576633946163030136382727607718762808536265853033993082778791913127484202194734898955801) (2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201) := by simp only [q11EdgeS005G025082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F00LogP4 = N3.frac (664823706290081025948551260590565535004820885529072651446742531169158981817441) (536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361) := by simp only [q11EdgeS005G025082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge10 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge9.trans hBridge8
  have hInt11 : (536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (664823706290081025948551260590565535004820885529072651446742531169158981817441 : Int) * (28554635731195595961 : Int) * (2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201 : Int) = (18983798758576633946163030136382727607718762808536265853033993082778791913127484202194734898955801 : Int) * 536272559765806675407202195625018651578416287732832659148111106900018844795041671494789232009483361 * 4812230195226173146336441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F00LogP4 * (q11EdgeS005G025082F00LogY ^ 2)) = N3.frac (18983798758576633946163030136382727607718762808536265853033993082778791913127484202194734898955801) (2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18983798758576633946163030136382727607718762808536265853033993082778791913127484202194734898955801 : Int) * 2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201 = (18983798758576633946163030136382727607718762808536265853033993082778791913127484202194734898955801 : Int) * 2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F00LogP4 * (q11EdgeS005G025082F00LogY ^ 2)) = q11EdgeS005G025082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 4 q11EdgeS005G025082F00LogP4 q11EdgeS005G025082F00LogP5 q11EdgeS005G025082F00LogP4_exact hBridge19
theorem q11EdgeS005G025082F00LogP6_exact : (q11EdgeS005G025082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F00LogP6 := by
  have hBridge1 : q11EdgeS005G025082F00LogP6 = N3.frac (542075458345478948742428794392429016980804076561976551165626363561997800974297378712795004553836587306027028793119761) (12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641) := by simp only [q11EdgeS005G025082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F00LogP5 = N3.frac (18983798758576633946163030136382727607718762808536265853033993082778791913127484202194734898955801) (2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201) := by simp only [q11EdgeS005G025082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge10 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge9.trans hBridge8
  have hInt11 : (2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18983798758576633946163030136382727607718762808536265853033993082778791913127484202194734898955801 : Int) * (28554635731195595961 : Int) * (12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641 : Int) = (542075458345478948742428794392429016980804076561976551165626363561997800974297378712795004553836587306027028793119761 : Int) * 2580667004976247464063231921541827167887131688742190592884553170111339452673287336353625067641659974364172532598526297458201 * 4812230195226173146336441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F00LogP5 * (q11EdgeS005G025082F00LogY ^ 2)) = N3.frac (542075458345478948742428794392429016980804076561976551165626363561997800974297378712795004553836587306027028793119761) (12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (542075458345478948742428794392429016980804076561976551165626363561997800974297378712795004553836587306027028793119761 : Int) * 12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641 = (542075458345478948742428794392429016980804076561976551165626363561997800974297378712795004553836587306027028793119761 : Int) * 12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F00LogP5 * (q11EdgeS005G025082F00LogY ^ 2)) = q11EdgeS005G025082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00LogY ^ 2) 5 q11EdgeS005G025082F00LogP5 q11EdgeS005G025082F00LogP6 q11EdgeS005G025082F00LogP5_exact hBridge19
def q11EdgeS005G025082F00LogPositive : QI := ⟨((-83698143 : Rat) / 17179869184), ((-2678340575 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082F00LogPositive_exact : logPos q11EdgeS005G025082F00LogArgument q11EdgeS005G025082F00LogK = q11EdgeS005G025082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082F00LogArgument q11EdgeS005G025082F00LogK q11EdgeS005G025082F00LogDown q11EdgeS005G025082F00LogUp q11EdgeS005G025082F00LogY q11EdgeS005G025082F00LogH0 q11EdgeS005G025082F00LogP6 q11EdgeS005G025082F00LogPositive
    q11EdgeS005G025082F00LogDown_exact q11EdgeS005G025082F00LogUp_exact q11EdgeS005G025082F00LogY_exact q11EdgeS005G025082F00LogH0_exact q11EdgeS005G025082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F00LogDown = N3.frac (1094167973995) (1099511627776) := by simp only [q11EdgeS005G025082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F00LogUp = N3.frac (273541993499) (274877906944) := by simp only [q11EdgeS005G025082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F00LogY = N3.frac (-5343653781) (2193679601771) := by simp only [q11EdgeS005G025082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082F00LogH0 = N3.frac (141936966014265727146280502849740169571338179731253098266001779176413047594468382696058448787249243125098348502741771773303156) (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055) := by simp only [q11EdgeS005G025082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F00LogP6 = N3.frac (542075458345478948742428794392429016980804076561976551165626363561997800974297378712795004553836587306027028793119761) (12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641) := by simp only [q11EdgeS005G025082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1094167973995 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2193679601771 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-5343653781 : Int) * 1 < (0 : Int) * 2193679601771 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082F00LogY) = N3.frac (5343653781) (2193679601771) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5343653781) (2193679601771))
  have hInt18 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-5343653781 : Int) * (141936966014265727146280502849740169571338179731253098266001779176413047594468382696058448787249243125098348502741771773303156 : Int) * (311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 : Int) = (-758462005105799552803936149139595331997462413350568182417084951048766647795913927878747703658979282614820045973531757603050484418632836 : Int) * 2193679601771 * 141936685273693610523477755684800494233792242880820482608650424356123669897030803499449378720291298590029489292918946360201055 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0) = N3.frac (-758462005105799552803936149139595331997462413350568182417084951048766647795913927878747703658979282614820045973531757603050484418632836) (311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-758462005105799552803936149139595331997462413350568182417084951048766647795913927878747703658979282614820045973531757603050484418632836 : Int) * (311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 : Int) = (-1516924010211599105607872298279190663994924826701136364834169902097533295591827855757495407317958565229640091947063515206100968837265672 : Int) * 1 * 311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) = N3.frac (-1516924010211599105607872298279190663994924826701136364834169902097533295591827855757495407317958565229640091947063515206100968837265672) (311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27242788575373178220978517264658740453228643061589564133543809336175465711659203841261326972857754210649365366128307252389238637114281362133864442111841970877211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5343653781 : Int) * (542075458345478948742428794392429016980804076561976551165626363561997800974297378712795004553836587306027028793119761 : Int) * (27242788575373178220978517264658740453228643061589564133543809336175465711659203841261326972857754210649365366128307252389238637114281362133864442111841970877211 : Int) = (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341 : Int) * 2193679601771 * 12418763685170590880519379774174368432457427496571267762674227416109175176598193557302500412036026583341323996006902035949559421279028909713480602641 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) = N3.frac (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341) (27242788575373178220978517264658740453228643061589564133543809336175465711659203841261326972857754210649365366128307252389238637114281362133864442111841970877211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2193679601771 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-5343653781 : Int) * (-5343653781 : Int) * (4812230195226173146336441 : Int) = (28554635731195595961 : Int) * 2193679601771 * 2193679601771 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) = N3.frac (28554635731195595961) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082F00LogY ^ 2) = (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogY) := pow_two q11EdgeS005G025082F00LogY
  have hBridge39 : (q11EdgeS005G025082F00LogY ^ 2) = N3.frac (28554635731195595961) (4812230195226173146336441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4812230195226173146336441 - (28554635731195595961 : Int) * 1) * (4812230195226173146336441 : Int) = (4812201640590441950740480 : Int) * 1 * 4812230195226173146336441 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2)) = N3.frac (4812201640590441950740480) (4812230195226173146336441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27242788575373178220978517264658740453228643061589564133543809336175465711659203841261326972857754210649365366128307252389238637114281362133864442111841970877211 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4812230195226173146336441 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (27242626923109568001742147926124024757914181294011476039003579855911864103704652243231117771873654082355593380513880592244381230340024789362690188668473264046080 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4812201640590441950740480 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341 : Int) * 4812230195226173146336441 * (27242626923109568001742147926124024757914181294011476039003579855911864103704652243231117771873654082355593380513880592244381230340024789362690188668473264046080 : Int) = (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341 : Int) * 27242788575373178220978517264658740453228643061589564133543809336175465711659203841261326972857754210649365366128307252389238637114281362133864442111841970877211 * (4812201640590441950740480 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))) = N3.frac (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341) (27242626923109568001742147926124024757914181294011476039003579855911864103704652243231117771873654082355593380513880592244381230340024789362690188668473264046080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (27242626923109568001742147926124024757914181294011476039003579855911864103704652243231117771873654082355593380513880592244381230340024789362690188668473264046080 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (13621313461554784000871073963062012378957090647005738019501789927955932051852326121615558885936827041177796690256940296122190615170012394681345094334236632023040 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341 : Int) * (13621313461554784000871073963062012378957090647005738019501789927955932051852326121615558885936827041177796690256940296122190615170012394681345094334236632023040 : Int) = (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341 : Int) * 1 * 27242626923109568001742147926124024757914181294011476039003579855911864103704652243231117771873654082355593380513880592244381230340024789362690188668473264046080 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2)))) = N3.frac (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341) (13621313461554784000871073963062012378957090647005738019501789927955932051852326121615558885936827041177796690256940296122190615170012394681345094334236632023040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G025082F00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G025082F00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G025082F00LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((273541993499 : Int) * 1099511627776 - (1094167973995 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082F00LogUp - q11EdgeS005G025082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1094167973995 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1094167973995 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1094167973995 : Int) = (1 : Int) * 1099511627776 * (1094167973995 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F00LogUp - q11EdgeS005G025082F00LogDown) / q11EdgeS005G025082F00LogDown) = N3.frac (1) (1094167973995) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (13621313461554784000871073963062012378957090647005738019501789927955932051852326121615558885936827041177796690256940296122190615170012394681345094334236632023040 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1516924010211599105607872298279190663994924826701136364834169902097533295591827855757495407317958565229640091947063515206100968837265672 : Int) * 13621313461554784000871073963062012378957090647005738019501789927955932051852326121615558885936827041177796690256940296122190615170012394681345094334236632023040 - (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341 : Int) * 311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405) * (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) = (-729974421059128953474314465030486208500951372615341488470487431029722531861967702456088118864579616361377085042547616488091921654214479826409494197890076610007 : Int) * 311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 * 13621313461554784000871073963062012378957090647005738019501789927955932051852326121615558885936827041177796690256940296122190615170012394681345094334236632023040 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))))) = N3.frac (-729974421059128953474314465030486208500951372615341488470487431029722531861967702456088118864579616361377085042547616488091921654214479826409494197890076610007) (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082F00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-729974421059128953474314465030486208500951372615341488470487431029722531861967702456088118864579616361377085042547616488091921654214479826409494197890076610007 : Int) * 1 + (0 : Int) * 149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440) * (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) = (-729974421059128953474314465030486208500951372615341488470487431029722531861967702456088118864579616361377085042547616488091921654214479826409494197890076610007 : Int) * 149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))))) + ((q11EdgeS005G025082F00LogK : Rat) * L2.lo)) = N3.frac (-729974421059128953474314465030486208500951372615341488470487431029722531861967702456088118864579616361377085042547616488091921654214479826409494197890076610007) (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13621313461554784000871073963062012378957090647005738019501789927955932051852326121615558885936827041177796690256940296122190615170012394681345094334236632023040 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (29966889615420524801916362718736427233705599423412623642903937841503050514075117467554229549061019490591152718565268651468819353374027268298959207535320590450688 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1516924010211599105607872298279190663994924826701136364834169902097533295591827855757495407317958565229640091947063515206100968837265672 : Int) * 13621313461554784000871073963062012378957090647005738019501789927955932051852326121615558885936827041177796690256940296122190615170012394681345094334236632023040 + (2896663572575126588703384822278374914363586908140619478469539274881350177089989671577015939162021097813987936498550277653466341 : Int) * 311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405) * (29966889615420524801916362718736427233705599423412623642903937841503050514075117467554229549061019490591152718565268651468819353374027268298959207535320590450688 : Int) = (-145994884211825790694862893006084496380470943966078002800879461356321306589997721765512357800106445331496221053954584427486071438012514418361305218356340070101 : Int) * 311363611227891959675409857936609979588369349133947186102684294141291531264945593595992266328901977488092343863236942621626760255894068405 * 13621313461554784000871073963062012378957090647005738019501789927955932051852326121615558885936827041177796690256940296122190615170012394681345094334236632023040 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))))) = N3.frac (-145994884211825790694862893006084496380470943966078002800879461356321306589997721765512357800106445331496221053954584427486071438012514418361305218356340070101) (29966889615420524801916362718736427233705599423412623642903937841503050514075117467554229549061019490591152718565268651468819353374027268298959207535320590450688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29966889615420524801916362718736427233705599423412623642903937841503050514075117467554229549061019490591152718565268651468819353374027268298959207535320590450688 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1094167973995 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-145994884211825790694862893006084496380470943966078002800879461356321306589997721765512357800106445331496221053954584427486071438012514418361305218356340070101 : Int) * 1094167973995 + (1 : Int) * 29966889615420524801916362718736427233705599423412623642903937841503050514075117467554229549061019490591152718565268651468819353374027268298959207535320590450688) * (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) = (-729974420922189789069757217560113503702419139318208367002888536200895647456260196157128218623409019433001773644701833874202047147549631279774770311699843543593 : Int) * 29966889615420524801916362718736427233705599423412623642903937841503050514075117467554229549061019490591152718565268651468819353374027268298959207535320590450688 * 1094167973995 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))))) + ((q11EdgeS005G025082F00LogUp - q11EdgeS005G025082F00LogDown) / q11EdgeS005G025082F00LogDown)) = N3.frac (-729974420922189789069757217560113503702419139318208367002888536200895647456260196157128218623409019433001773644701833874202047147549631279774770311699843543593) (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082F00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-729974420922189789069757217560113503702419139318208367002888536200895647456260196157128218623409019433001773644701833874202047147549631279774770311699843543593 : Int) * 1 + (0 : Int) * 149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440) * (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Int) = (-729974420922189789069757217560113503702419139318208367002888536200895647456260196157128218623409019433001773644701833874202047147549631279774770311699843543593 : Int) * 149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))))) + ((q11EdgeS005G025082F00LogUp - q11EdgeS005G025082F00LogDown) / q11EdgeS005G025082F00LogDown)) + ((q11EdgeS005G025082F00LogK : Rat) * L2.hi)) = N3.frac (-729974420922189789069757217560113503702419139318208367002888536200895647456260196157128218623409019433001773644701833874202047147549631279774770311699843543593) (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Nat) := by decide +kernel
  have hInt114 : (-5356681152 : Int) * 149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 ≤ (-729974421059128953474314465030486208500951372615341488470487431029722531861967702456088118864579616361377085042547616488091921654214479826409494197890076610007 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-729974421059128953474314465030486208500951372615341488470487431029722531861967702456088118864579616361377085042547616488091921654214479826409494197890076610007 : Int) * 1099511627776 < ((-5356681152 : Int)+1) * 149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))))) + ((q11EdgeS005G025082F00LogK : Rat) * L2.lo))) = N3.frac (-5356681152) 1099511627776 := root129_rdn_cert (-5356681152 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 : Nat) := by decide +kernel
  have hInt118 : ((-5356681150 : Int)-1) * 149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 < (-729974420922189789069757217560113503702419139318208367002888536200895647456260196157128218623409019433001773644701833874202047147549631279774770311699843543593 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-729974420922189789069757217560113503702419139318208367002888536200895647456260196157128218623409019433001773644701833874202047147549631279774770311699843543593 : Int) * 1099511627776 ≤ (-5356681150 : Int) * 149834448077102624009581813593682136168527997117063118214519689207515252570375587337771147745305097452955763592826343257344096766870136341494796037676602952253440 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))))) + ((q11EdgeS005G025082F00LogUp - q11EdgeS005G025082F00LogDown) / q11EdgeS005G025082F00LogDown)) + ((q11EdgeS005G025082F00LogK : Rat) * L2.hi))) = N3.frac (-5356681150) 1099511627776 := root129_rup_cert (-5356681150 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082F00LogPositive.lo = N3.frac (-83698143) (17179869184) := by simp only [q11EdgeS005G025082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082F00LogPositive.hi = N3.frac (-2678340575) (549755813888) := by simp only [q11EdgeS005G025082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-5356681152 : Int) * 17179869184 = (-83698143 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))))) + ((q11EdgeS005G025082F00LogK : Rat) * L2.lo))) = q11EdgeS005G025082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-5356681150 : Int) * 549755813888 = (-2678340575 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082F00LogY * q11EdgeS005G025082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F00LogY) * q11EdgeS005G025082F00LogP6) / ((1 : Rat) - (q11EdgeS005G025082F00LogY ^ 2))))) + ((q11EdgeS005G025082F00LogUp - q11EdgeS005G025082F00LogDown) / q11EdgeS005G025082F00LogDown)) + ((q11EdgeS005G025082F00LogK : Rat) * L2.hi))) = q11EdgeS005G025082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082F00LogValue : QI := ⟨((-83698143 : Rat) / 17179869184), ((-2678340575 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082F00LogValue_exact : logI q11EdgeS005G025082F00LogArgument = q11EdgeS005G025082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082F00LogArgument q11EdgeS005G025082F00LogK q11EdgeS005G025082F00LogPositive q11EdgeS005G025082F00LogValue q11EdgeS005G025082F00LogK_exact q11EdgeS005G025082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F00LogArgument = N3.frac (1688178851370865632313434319873852351291447561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (1688178851370865632313434319873852351291447561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F00LogPositive.lo = N3.frac (-83698143) (17179869184) := by simp only [q11EdgeS005G025082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082F00LogPositive.hi = N3.frac (-2678340575) (549755813888) := by simp only [q11EdgeS005G025082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082F00LogValue.lo = N3.frac (-83698143) (17179869184) := by simp only [q11EdgeS005G025082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082F00LogValue.hi = N3.frac (-2678340575) (549755813888) := by simp only [q11EdgeS005G025082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-83698143 : Int) * 17179869184 = (-83698143 : Int) * 17179869184 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F00LogPositive.lo = q11EdgeS005G025082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-2678340575 : Int) * 549755813888 = (-2678340575 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082F00LogPositive.hi = q11EdgeS005G025082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082F00AtanMagnitude : Rat := ((27190444212972803155581 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082F00AtanReduced : Rat := ((27190444212972803155581 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082F00AtanRatio : Rat := ((16351131610941212622324 : Rat) / 204785526293518409466743)
def q11EdgeS005G025082F00AtanDown : Rat := ((87790673779 : Rat) / 1099511627776)
def q11EdgeS005G025082F00AtanUp : Rat := ((21947668445 : Rat) / 274877906944)
def q11EdgeS005G025082F00AtanIndex : Nat := 3
theorem q11EdgeS005G025082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082F00AtanArgument = q11EdgeS005G025082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082F00AtanArgument = N3.frac (27190444212972803155581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 30803548413650000000000 ≤ (27190444212972803155581 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G025082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082F00AtanMagnitude = N3.frac (27190444212972803155581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27190444212972803155581 : Int) * 30803548413650000000000 = (27190444212972803155581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082F00AtanArgument = q11EdgeS005G025082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082F00AtanMagnitude = q11EdgeS005G025082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G025082F00AtanMagnitude = N3.frac (27190444212972803155581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (27190444212972803155581 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082F00AtanReduced = N3.frac (27190444212972803155581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27190444212972803155581 : Int) * 30803548413650000000000 = (27190444212972803155581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082F00AtanMagnitude = q11EdgeS005G025082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082F00AtanIndex_exact : atIdx q11EdgeS005G025082F00AtanReduced = q11EdgeS005G025082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G025082F00AtanReduced = N3.frac (27190444212972803155581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 30803548413650000000000 ≤ (27190444212972803155581 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 30803548413650000000000 ≤ (27190444212972803155581 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 30803548413650000000000 ≤ (27190444212972803155581 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G025082F00AtanIndex]
theorem q11EdgeS005G025082F00AtanRatio_exact : (q11EdgeS005G025082F00AtanReduced - (q11EdgeS005G025082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082F00AtanReduced * ((q11EdgeS005G025082F00AtanIndex : Rat) / 4)) = q11EdgeS005G025082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G025082F00AtanReduced = N3.frac (27190444212972803155581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G025082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G025082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((27190444212972803155581 : Int) * 4 - (3 : Int) * 30803548413650000000000) * (30803548413650000000000 : Int) = (4087782902735303155581 : Int) * 30803548413650000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082F00AtanReduced - ((q11EdgeS005G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4087782902735303155581) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27190444212972803155581 : Int) * (3 : Int) * (123214193654600000000000 : Int) = (81571332638918409466743 : Int) * 30803548413650000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F00AtanReduced * ((q11EdgeS005G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (81571332638918409466743) (123214193654600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 123214193654600000000000 + (81571332638918409466743 : Int) * 1) * (123214193654600000000000 : Int) = (204785526293518409466743 : Int) * 1 * 123214193654600000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082F00AtanReduced * ((q11EdgeS005G025082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (204785526293518409466743) (123214193654600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (123214193654600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (204785526293518409466743 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (204785526293518409466743 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4087782902735303155581 : Int) * 123214193654600000000000 * (204785526293518409466743 : Int) = (16351131610941212622324 : Int) * 30803548413650000000000 * (204785526293518409466743 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082F00AtanReduced - ((q11EdgeS005G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F00AtanReduced * ((q11EdgeS005G025082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16351131610941212622324) (204785526293518409466743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082F00AtanRatio = N3.frac (16351131610941212622324) (204785526293518409466743) := by simp only [q11EdgeS005G025082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (204785526293518409466743 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (204785526293518409466743 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (16351131610941212622324 : Int) * 204785526293518409466743 = (16351131610941212622324 : Int) * 204785526293518409466743 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082F00AtanReduced - ((q11EdgeS005G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F00AtanReduced * ((q11EdgeS005G025082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082F00AtanDown_exact : rdn q11EdgeS005G025082F00AtanRatio = q11EdgeS005G025082F00AtanDown := by
  have hBridge1 : q11EdgeS005G025082F00AtanRatio = N3.frac (16351131610941212622324) (204785526293518409466743) := by simp only [q11EdgeS005G025082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (204785526293518409466743 : Nat) := by decide +kernel
  have hInt3 : (87790673779 : Int) * 204785526293518409466743 ≤ (16351131610941212622324 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16351131610941212622324 : Int) * 1099511627776 < ((87790673779 : Int)+1) * 204785526293518409466743 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082F00AtanRatio) = N3.frac (87790673779) 1099511627776 := root129_rdn_cert (87790673779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87790673779 : Int) * 1099511627776 = (87790673779 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082F00AtanRatio) = q11EdgeS005G025082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082F00AtanUp_exact : rup q11EdgeS005G025082F00AtanRatio = q11EdgeS005G025082F00AtanUp := by
  have hBridge1 : q11EdgeS005G025082F00AtanRatio = N3.frac (16351131610941212622324) (204785526293518409466743) := by simp only [q11EdgeS005G025082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (204785526293518409466743 : Nat) := by decide +kernel
  have hInt3 : ((87790673780 : Int)-1) * 204785526293518409466743 < (16351131610941212622324 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16351131610941212622324 : Int) * 1099511627776 ≤ (87790673780 : Int) * 204785526293518409466743 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082F00AtanRatio) = N3.frac (87790673780) 1099511627776 := root129_rup_cert (87790673780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F00AtanUp = N3.frac (21947668445) (274877906944) := by simp only [q11EdgeS005G025082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87790673780 : Int) * 274877906944 = (21947668445 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082F00AtanRatio) = q11EdgeS005G025082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082F00AtanH0 : Rat := ((8928554060534249860435753370622760195003086569246093111161710600996910995824103161607219358626577336901314693303067624875693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G025082F00AtanH1 : Rat := ((2457670896325523636298155365057605062155386260325700483774050487322828213817504127443406708899443867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G025082F00AtanH2 : Rat := ((1218876795034476150451925027964422829598585324710014857751024835947703635293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G025082F00AtanH3 : Rat := ((143974961786225754986315763380342551283958348434095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G025082F00AtanH4 : Rat := ((13228819194137783738500367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G025082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F00AtanP1 : Rat := ((7707202402570798140841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G025082F00AtanP2 : Rat := ((59400968874193083208619589517751542072187281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G025082F00AtanP3 : Rat := ((457815290022214129314802288155010383340711021498414254609166843321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G025082F00AtanP4 : Rat := ((3528475103192855487206645852026682878118841452110380552053143104622934106285607538172961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G025082F00AtanP5 : Rat := ((27194671792739220709144178716274925559046143059916814660235520522628552357801447256434226385597623076696000201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G025082F00AtanP6 : Rat := ((209594839778124036109200889229914045580519196158355714897488250333900282291336356090122472670281555378101273403826438069671762309041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G025082F00AtanH6_exact : hsum (-q11EdgeS005G025082F00AtanDown ^ 2) 6 0 = q11EdgeS005G025082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge8 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (-7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082F00AtanH5_exact : hsum (-q11EdgeS005G025082F00AtanDown ^ 2) 5 1 = q11EdgeS005G025082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge8 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (-7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7707202402570798140841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH6)) = q11EdgeS005G025082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F00AtanDown ^ 2) 5 0 q11EdgeS005G025082F00AtanH6 q11EdgeS005G025082F00AtanH5 q11EdgeS005G025082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_500a9126c888ffcf : q11EdgeS005G025082F00AtanH4 = N3.frac (13228819194137783738500367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanH4_exact : hsum (-q11EdgeS005G025082F00AtanDown ^ 2) 4 2 = q11EdgeS005G025082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge8 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (-7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F00AtanH4 = N3.frac (13228819194137783738500367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_500a9126c888ffcf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7707202402570798140841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7707202402570798140841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH5) = N3.frac (-7707202402570798140841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7707202402570798140841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13228819194137783738500367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH5)) = N3.frac (13228819194137783738500367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13228819194137783738500367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13228819194137783738500367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH5)) = q11EdgeS005G025082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F00AtanDown ^ 2) 4 1 q11EdgeS005G025082F00AtanH5 q11EdgeS005G025082F00AtanH4 q11EdgeS005G025082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e7163f0bc1f4974 : q11EdgeS005G025082F00AtanH3 = N3.frac (143974961786225754986315763380342551283958348434095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanH3_exact : hsum (-q11EdgeS005G025082F00AtanDown ^ 2) 3 3 = q11EdgeS005G025082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge8 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (-7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F00AtanH3 = N3.frac (143974961786225754986315763380342551283958348434095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e7163f0bc1f4974
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F00AtanH4 = N3.frac (13228819194137783738500367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_500a9126c888ffcf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7707202402570798140841 : Int) * (13228819194137783738500367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-101957187076233416549862151224209665996996188647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH4) = N3.frac (-101957187076233416549862151224209665996996188647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-101957187076233416549862151224209665996996188647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143974961786225754986315763380342551283958348434095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH4)) = N3.frac (143974961786225754986315763380342551283958348434095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143974961786225754986315763380342551283958348434095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143974961786225754986315763380342551283958348434095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH4)) = q11EdgeS005G025082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F00AtanDown ^ 2) 3 2 q11EdgeS005G025082F00AtanH4 q11EdgeS005G025082F00AtanH3 q11EdgeS005G025082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10707b7ae9be8bd8 : q11EdgeS005G025082F00AtanH2 = N3.frac (1218876795034476150451925027964422829598585324710014857751024835947703635293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanH2_exact : hsum (-q11EdgeS005G025082F00AtanDown ^ 2) 2 4 = q11EdgeS005G025082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge8 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (-7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F00AtanH2 = N3.frac (1218876795034476150451925027964422829598585324710014857751024835947703635293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10707b7ae9be8bd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F00AtanH3 = N3.frac (143974961786225754986315763380342551283958348434095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e7163f0bc1f4974
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7707202402570798140841 : Int) * (143974961786225754986315763380342551283958348434095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1109644171388837989860028010083940373972203164957816045449652309616373895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH3) = N3.frac (-1109644171388837989860028010083940373972203164957816045449652309616373895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1109644171388837989860028010083940373972203164957816045449652309616373895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218876795034476150451925027964422829598585324710014857751024835947703635293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH3)) = N3.frac (1218876795034476150451925027964422829598585324710014857751024835947703635293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218876795034476150451925027964422829598585324710014857751024835947703635293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218876795034476150451925027964422829598585324710014857751024835947703635293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH3)) = q11EdgeS005G025082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F00AtanDown ^ 2) 2 3 q11EdgeS005G025082F00AtanH3 q11EdgeS005G025082F00AtanH2 q11EdgeS005G025082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cf58a8c68364e23a : q11EdgeS005G025082F00AtanH1 = N3.frac (2457670896325523636298155365057605062155386260325700483774050487322828213817504127443406708899443867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanH1_exact : hsum (-q11EdgeS005G025082F00AtanDown ^ 2) 1 5 = q11EdgeS005G025082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge8 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (-7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F00AtanH1 = N3.frac (2457670896325523636298155365057605062155386260325700483774050487322828213817504127443406708899443867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf58a8c68364e23a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F00AtanH2 = N3.frac (1218876795034476150451925027964422829598585324710014857751024835947703635293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10707b7ae9be8bd8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7707202402570798140841 : Int) * (1218876795034476150451925027964422829598585324710014857751024835947703635293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9394130163127508868094705568227630210737462996233465514782569711835569459135707833114501512301413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH2) = N3.frac (-9394130163127508868094705568227630210737462996233465514782569711835569459135707833114501512301413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9394130163127508868094705568227630210737462996233465514782569711835569459135707833114501512301413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457670896325523636298155365057605062155386260325700483774050487322828213817504127443406708899443867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH2)) = N3.frac (2457670896325523636298155365057605062155386260325700483774050487322828213817504127443406708899443867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457670896325523636298155365057605062155386260325700483774050487322828213817504127443406708899443867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457670896325523636298155365057605062155386260325700483774050487322828213817504127443406708899443867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH2)) = q11EdgeS005G025082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F00AtanDown ^ 2) 1 4 q11EdgeS005G025082F00AtanH2 q11EdgeS005G025082F00AtanH1 q11EdgeS005G025082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1d91246ab865bd7c : q11EdgeS005G025082F00AtanH0 = N3.frac (8928554060534249860435753370622760195003086569246093111161710600996910995824103161607219358626577336901314693303067624875693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanH0_exact : hsum (-q11EdgeS005G025082F00AtanDown ^ 2) 0 6 = q11EdgeS005G025082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge8 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (-7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F00AtanH0 = N3.frac (8928554060534249860435753370622760195003086569246093111161710600996910995824103161607219358626577336901314693303067624875693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d91246ab865bd7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F00AtanH1 = N3.frac (2457670896325523636298155365057605062155386260325700483774050487322828213817504127443406708899443867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf58a8c68364e23a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7707202402570798140841 : Int) * (2457670896325523636298155365057605062155386260325700483774050487322828213817504127443406708899443867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18941767036888402722006560367675949549344002907166360796524069416433014464251577784501790489100249024089797582502439672147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH1) = N3.frac (-18941767036888402722006560367675949549344002907166360796524069416433014464251577784501790489100249024089797582502439672147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18941767036888402722006560367675949549344002907166360796524069416433014464251577784501790489100249024089797582502439672147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928554060534249860435753370622760195003086569246093111161710600996910995824103161607219358626577336901314693303067624875693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH1)) = N3.frac (8928554060534249860435753370622760195003086569246093111161710600996910995824103161607219358626577336901314693303067624875693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928554060534249860435753370622760195003086569246093111161710600996910995824103161607219358626577336901314693303067624875693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928554060534249860435753370622760195003086569246093111161710600996910995824103161607219358626577336901314693303067624875693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F00AtanDown ^ 2)) * q11EdgeS005G025082F00AtanH1)) = q11EdgeS005G025082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F00AtanDown ^ 2) 0 5 q11EdgeS005G025082F00AtanH1 q11EdgeS005G025082F00AtanH0 q11EdgeS005G025082F00AtanH1_exact hBridge33
theorem q11EdgeS005G025082F00AtanP0_exact : (q11EdgeS005G025082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G025082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3da7dc8d8d7d6043 : q11EdgeS005G025082F00AtanP1 = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanP1_exact : (q11EdgeS005G025082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G025082F00AtanP1 = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3da7dc8d8d7d6043
  have hBridge2 : q11EdgeS005G025082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge10 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7707202402570798140841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F00AtanP0 * (q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7707202402570798140841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7707202402570798140841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F00AtanP0 * (q11EdgeS005G025082F00AtanDown ^ 2)) = q11EdgeS005G025082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00AtanDown ^ 2) 0 q11EdgeS005G025082F00AtanP0 q11EdgeS005G025082F00AtanP1 q11EdgeS005G025082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7d0f7e5c76cf2826 : q11EdgeS005G025082F00AtanP2 = N3.frac (59400968874193083208619589517751542072187281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanP2_exact : (q11EdgeS005G025082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G025082F00AtanP2 = N3.frac (59400968874193083208619589517751542072187281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d0f7e5c76cf2826
  have hBridge2 : q11EdgeS005G025082F00AtanP1 = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3da7dc8d8d7d6043
  have hBridge3 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge10 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7707202402570798140841 : Int) * (7707202402570798140841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (59400968874193083208619589517751542072187281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F00AtanP1 * (q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (59400968874193083208619589517751542072187281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59400968874193083208619589517751542072187281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (59400968874193083208619589517751542072187281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F00AtanP1 * (q11EdgeS005G025082F00AtanDown ^ 2)) = q11EdgeS005G025082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00AtanDown ^ 2) 1 q11EdgeS005G025082F00AtanP1 q11EdgeS005G025082F00AtanP2 q11EdgeS005G025082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a14d093405d828cf : q11EdgeS005G025082F00AtanP3 = N3.frac (457815290022214129314802288155010383340711021498414254609166843321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanP3_exact : (q11EdgeS005G025082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G025082F00AtanP3 = N3.frac (457815290022214129314802288155010383340711021498414254609166843321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a14d093405d828cf
  have hBridge2 : q11EdgeS005G025082F00AtanP2 = N3.frac (59400968874193083208619589517751542072187281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d0f7e5c76cf2826
  have hBridge3 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge10 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59400968874193083208619589517751542072187281 : Int) * (7707202402570798140841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (457815290022214129314802288155010383340711021498414254609166843321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F00AtanP2 * (q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (457815290022214129314802288155010383340711021498414254609166843321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (457815290022214129314802288155010383340711021498414254609166843321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (457815290022214129314802288155010383340711021498414254609166843321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F00AtanP2 * (q11EdgeS005G025082F00AtanDown ^ 2)) = q11EdgeS005G025082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00AtanDown ^ 2) 2 q11EdgeS005G025082F00AtanP2 q11EdgeS005G025082F00AtanP3 q11EdgeS005G025082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c8e5516c0d10d1b : q11EdgeS005G025082F00AtanP4 = N3.frac (3528475103192855487206645852026682878118841452110380552053143104622934106285607538172961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanP4_exact : (q11EdgeS005G025082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G025082F00AtanP4 = N3.frac (3528475103192855487206645852026682878118841452110380552053143104622934106285607538172961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c8e5516c0d10d1b
  have hBridge2 : q11EdgeS005G025082F00AtanP3 = N3.frac (457815290022214129314802288155010383340711021498414254609166843321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a14d093405d828cf
  have hBridge3 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge10 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (457815290022214129314802288155010383340711021498414254609166843321 : Int) * (7707202402570798140841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3528475103192855487206645852026682878118841452110380552053143104622934106285607538172961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F00AtanP3 * (q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (3528475103192855487206645852026682878118841452110380552053143104622934106285607538172961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3528475103192855487206645852026682878118841452110380552053143104622934106285607538172961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3528475103192855487206645852026682878118841452110380552053143104622934106285607538172961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F00AtanP3 * (q11EdgeS005G025082F00AtanDown ^ 2)) = q11EdgeS005G025082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00AtanDown ^ 2) 3 q11EdgeS005G025082F00AtanP3 q11EdgeS005G025082F00AtanP4 q11EdgeS005G025082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_69faf7aa2da22c88 : q11EdgeS005G025082F00AtanP5 = N3.frac (27194671792739220709144178716274925559046143059916814660235520522628552357801447256434226385597623076696000201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanP5_exact : (q11EdgeS005G025082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G025082F00AtanP5 = N3.frac (27194671792739220709144178716274925559046143059916814660235520522628552357801447256434226385597623076696000201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69faf7aa2da22c88
  have hBridge2 : q11EdgeS005G025082F00AtanP4 = N3.frac (3528475103192855487206645852026682878118841452110380552053143104622934106285607538172961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c8e5516c0d10d1b
  have hBridge3 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge10 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3528475103192855487206645852026682878118841452110380552053143104622934106285607538172961 : Int) * (7707202402570798140841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27194671792739220709144178716274925559046143059916814660235520522628552357801447256434226385597623076696000201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F00AtanP4 * (q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (27194671792739220709144178716274925559046143059916814660235520522628552357801447256434226385597623076696000201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27194671792739220709144178716274925559046143059916814660235520522628552357801447256434226385597623076696000201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27194671792739220709144178716274925559046143059916814660235520522628552357801447256434226385597623076696000201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F00AtanP4 * (q11EdgeS005G025082F00AtanDown ^ 2)) = q11EdgeS005G025082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00AtanDown ^ 2) 4 q11EdgeS005G025082F00AtanP4 q11EdgeS005G025082F00AtanP5 q11EdgeS005G025082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73db0f30b2fc77a0 : q11EdgeS005G025082F00AtanP6 = N3.frac (209594839778124036109200889229914045580519196158355714897488250333900282291336356090122472670281555378101273403826438069671762309041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanP6_exact : (q11EdgeS005G025082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G025082F00AtanP6 = N3.frac (209594839778124036109200889229914045580519196158355714897488250333900282291336356090122472670281555378101273403826438069671762309041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73db0f30b2fc77a0
  have hBridge2 : q11EdgeS005G025082F00AtanP5 = N3.frac (27194671792739220709144178716274925559046143059916814660235520522628552357801447256434226385597623076696000201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69faf7aa2da22c88
  have hBridge3 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87790673779 : Int) * (87790673779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7707202402570798140841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F00AtanDown ^ 2) = (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanDown) := pow_two q11EdgeS005G025082F00AtanDown
  have hBridge10 : (q11EdgeS005G025082F00AtanDown ^ 2) = N3.frac (7707202402570798140841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27194671792739220709144178716274925559046143059916814660235520522628552357801447256434226385597623076696000201 : Int) * (7707202402570798140841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (209594839778124036109200889229914045580519196158355714897488250333900282291336356090122472670281555378101273403826438069671762309041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F00AtanP5 * (q11EdgeS005G025082F00AtanDown ^ 2)) = N3.frac (209594839778124036109200889229914045580519196158355714897488250333900282291336356090122472670281555378101273403826438069671762309041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209594839778124036109200889229914045580519196158355714897488250333900282291336356090122472670281555378101273403826438069671762309041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (209594839778124036109200889229914045580519196158355714897488250333900282291336356090122472670281555378101273403826438069671762309041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F00AtanP5 * (q11EdgeS005G025082F00AtanDown ^ 2)) = q11EdgeS005G025082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F00AtanDown ^ 2) 5 q11EdgeS005G025082F00AtanP5 q11EdgeS005G025082F00AtanP6 q11EdgeS005G025082F00AtanP5_exact hBridge19
def q11EdgeS005G025082F00AtanSeries : QI := ⟨((12318916744862138161400427793810056045426756866218290147981693448417013262105714263858666466677563461843640664800729436818003585261048846358248040571857811939301 : Rat) / (45045 * 2 ^ 520)), ((12318916745002884840121790394678403098027579289943366873935208855537443815001421167901428777250163660973057570611843858640791517912555827416819855033738070974491 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G025082F00AtanShifted : QI := ⟨((10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G025082F00AtanPositive : QI := ⟨((10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G025082F00AtanValue : QI := ⟨((49696360833 : Rat) / 68719476736), ((397570886665 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_08a33c85c76d77a1 : q11EdgeS005G025082F00AtanSeries.lo = N3.frac (12318916744862138161400427793810056045426756866218290147981693448417013262105714263858666466677563461843640664800729436818003585261048846358248040571857811939301) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12fb476732c7d0dd : q11EdgeS005G025082F00AtanSeries.hi = N3.frac (12318916745002884840121790394678403098027579289943366873935208855537443815001421167901428777250163660973057570611843858640791517912555827416819855033738070974491) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanSeries_exact : atser q11EdgeS005G025082F00AtanRatio = q11EdgeS005G025082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082F00AtanRatio q11EdgeS005G025082F00AtanDown q11EdgeS005G025082F00AtanUp q11EdgeS005G025082F00AtanH0 q11EdgeS005G025082F00AtanP6 q11EdgeS005G025082F00AtanSeries
    q11EdgeS005G025082F00AtanDown_exact q11EdgeS005G025082F00AtanUp_exact q11EdgeS005G025082F00AtanH0_exact q11EdgeS005G025082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F00AtanDown = N3.frac (87790673779) (1099511627776) := by simp only [q11EdgeS005G025082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F00AtanUp = N3.frac (21947668445) (274877906944) := by simp only [q11EdgeS005G025082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F00AtanH0 = N3.frac (8928554060534249860435753370622760195003086569246093111161710600996910995824103161607219358626577336901314693303067624875693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d91246ab865bd7c
  have hBridge7 : q11EdgeS005G025082F00AtanP6 = N3.frac (209594839778124036109200889229914045580519196158355714897488250333900282291336356090122472670281555378101273403826438069671762309041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73db0f30b2fc77a0
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87790673779 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (87790673779 : Int) * (8928554060534249860435753370622760195003086569246093111161710600996910995824103161607219358626577336901314693303067624875693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (783843776846528147953991502948442422352062398898780054292256919087725845421091871925901912044479460463217896955989045835438309589553847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanH0) = N3.frac (783843776846528147953991502948442422352062398898780054292256919087725845421091871925901912044479460463217896955989045835438309589553847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87790673779 : Int) * (209594839778124036109200889229914045580519196158355714897488250333900282291336356090122472670281555378101273403826438069671762309041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18400472204723059994661671686760098503769497427385516591605721411548927507354720675470521922353531056279611893819815754910100158481046213335939 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanP6) = N3.frac (18400472204723059994661671686760098503769497427385516591605721411548927507354720675470521922353531056279611893819815754910100158481046213335939) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (18400472204723059994661671686760098503769497427385516591605721411548927507354720675470521922353531056279611893819815754910100158481046213335939 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18400472204723059994661671686760098503769497427385516591605721411548927507354720675470521922353531056279611893819815754910100158481046213335939 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanP6) / (13 : Rat)) = N3.frac (18400472204723059994661671686760098503769497427385516591605721411548927507354720675470521922353531056279611893819815754910100158481046213335939) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((783843776846528147953991502948442422352062398898780054292256919087725845421091871925901912044479460463217896955989045835438309589553847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18400472204723059994661671686760098503769497427385516591605721411548927507354720675470521922353531056279611893819815754910100158481046213335939 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12318916744862138161400427793810056045426756866218290147981693448417013262105714263858666466677563461843640664800729436818003585261048846358248040571857811939301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanH0) - ((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanP6) / (13 : Rat))) = N3.frac (12318916744862138161400427793810056045426756866218290147981693448417013262105714263858666466677563461843640664800729436818003585261048846358248040571857811939301) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((783843776846528147953991502948442422352062398898780054292256919087725845421091871925901912044479460463217896955989045835438309589553847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18400472204723059994661671686760098503769497427385516591605721411548927507354720675470521922353531056279611893819815754910100158481046213335939 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12318916744862265676672806524615819050811546113700921270598865230046993089755096297926292434891844472560562574770949454528427756584230373352346314222116229996571 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanH0) + ((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanP6) / (13 : Rat))) = N3.frac (12318916744862265676672806524615819050811546113700921270598865230046993089755096297926292434891844472560562574770949454528427756584230373352346314222116229996571) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((21947668445 : Int) * 1099511627776 - (87790673779 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082F00AtanUp - q11EdgeS005G025082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12318916744862265676672806524615819050811546113700921270598865230046993089755096297926292434891844472560562574770949454528427756584230373352346314222116229996571 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12318916745002884840121790394678403098027579289943366873935208855537443815001421167901428777250163660973057570611843858640791517912555827416819855033738070974491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanH0) + ((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F00AtanUp - q11EdgeS005G025082F00AtanDown)) = N3.frac (12318916745002884840121790394678403098027579289943366873935208855537443815001421167901428777250163660973057570611843858640791517912555827416819855033738070974491) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G025082F00AtanSeries.lo = N3.frac (12318916744862138161400427793810056045426756866218290147981693448417013262105714263858666466677563461843640664800729436818003585261048846358248040571857811939301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08a33c85c76d77a1
  have hBridge52 : q11EdgeS005G025082F00AtanSeries.hi = N3.frac (12318916745002884840121790394678403098027579289943366873935208855537443815001421167901428777250163660973057570611843858640791517912555827416819855033738070974491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12fb476732c7d0dd
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12318916744862138161400427793810056045426756866218290147981693448417013262105714263858666466677563461843640664800729436818003585261048846358248040571857811939301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12318916744862138161400427793810056045426756866218290147981693448417013262105714263858666466677563461843640664800729436818003585261048846358248040571857811939301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanH0) - ((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanP6) / (13 : Rat))) = q11EdgeS005G025082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12318916745002884840121790394678403098027579289943366873935208855537443815001421167901428777250163660973057570611843858640791517912555827416819855033738070974491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12318916745002884840121790394678403098027579289943366873935208855537443815001421167901428777250163660973057570611843858640791517912555827416819855033738070974491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanH0) + ((q11EdgeS005G025082F00AtanDown * q11EdgeS005G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F00AtanUp - q11EdgeS005G025082F00AtanDown)) = q11EdgeS005G025082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_80d190a733c069a9 : q11EdgeS005G025082F00AtanShifted.lo = N3.frac (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc51b1119568229a : q11EdgeS005G025082F00AtanShifted.hi = N3.frac (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanShifted_exact : atanS q11EdgeS005G025082F00AtanReduced = q11EdgeS005G025082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082F00AtanReduced q11EdgeS005G025082F00AtanRatio q11EdgeS005G025082F00AtanIndex q11EdgeS005G025082F00AtanSeries q11EdgeS005G025082F00AtanShifted
    q11EdgeS005G025082F00AtanIndex_exact q11EdgeS005G025082F00AtanRatio_exact q11EdgeS005G025082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F00AtanSeries.lo = N3.frac (12318916744862138161400427793810056045426756866218290147981693448417013262105714263858666466677563461843640664800729436818003585261048846358248040571857811939301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08a33c85c76d77a1
  have hBridge9 : q11EdgeS005G025082F00AtanSeries.hi = N3.frac (12318916745002884840121790394678403098027579289943366873935208855537443815001421167901428777250163660973057570611843858640791517912555827416819855033738070974491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12fb476732c7d0dd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12318916744862138161400427793810056045426756866218290147981693448417013262105714263858666466677563461843640664800729436818003585261048846358248040571857811939301 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G025082F00AtanSeries.lo) = N3.frac (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12318916745002884840121790394678403098027579289943366873935208855537443815001421167901428777250163660973057570611843858640791517912555827416819855033738070974491 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G025082F00AtanSeries.hi) = N3.frac (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082F00AtanShifted.lo = N3.frac (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80d190a733c069a9
  have hBridge21 : q11EdgeS005G025082F00AtanShifted.hi = N3.frac (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc51b1119568229a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G025082F00AtanSeries.lo) = q11EdgeS005G025082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G025082F00AtanSeries.hi) = q11EdgeS005G025082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_77e014cd54e6a1a3 : q11EdgeS005G025082F00AtanPositive.lo = N3.frac (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0e77d61e7fd4924 : q11EdgeS005G025082F00AtanPositive.hi = N3.frac (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F00AtanPositive_exact : atanP q11EdgeS005G025082F00AtanMagnitude = q11EdgeS005G025082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082F00AtanMagnitude q11EdgeS005G025082F00AtanReduced q11EdgeS005G025082F00AtanShifted q11EdgeS005G025082F00AtanPositive
    q11EdgeS005G025082F00AtanReduced_exact q11EdgeS005G025082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F00AtanMagnitude = N3.frac (27190444212972803155581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (27190444212972803155581 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F00AtanShifted.lo = N3.frac (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80d190a733c069a9
  have hBridge10 : q11EdgeS005G025082F00AtanShifted.hi = N3.frac (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc51b1119568229a
  have hBridge11 : q11EdgeS005G025082F00AtanPositive.lo = N3.frac (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77e014cd54e6a1a3
  have hBridge12 : q11EdgeS005G025082F00AtanPositive.hi = N3.frac (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0e77d61e7fd4924
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G025082F00AtanShifted.lo = q11EdgeS005G025082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G025082F00AtanShifted.hi = q11EdgeS005G025082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G025082F00AtanValue_exact : atanI q11EdgeS005G025082F00AtanArgument = q11EdgeS005G025082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082F00AtanArgument q11EdgeS005G025082F00AtanMagnitude q11EdgeS005G025082F00AtanPositive q11EdgeS005G025082F00AtanValue
    q11EdgeS005G025082F00AtanMagnitude_exact q11EdgeS005G025082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F00AtanArgument = N3.frac (27190444212972803155581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 30803548413650000000000 ≤ (27190444212972803155581 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G025082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F00AtanPositive.lo = N3.frac (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77e014cd54e6a1a3
  have hBridge10 : q11EdgeS005G025082F00AtanPositive.hi = N3.frac (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0e77d61e7fd4924
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (795141773328 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7506167349060857504240119662060979016667489868316631349380868778524544028279995134286973898209532221606817682447719223056007680283667252794444545171045496951779390051355459584 rfl
  have hInt13 : (10663239573363923977984035007046008838357379316301762918595976163357919942115234929174443733028187962139954581415125045757444230722362541253441695084884862998428030980859857109 : Int) * 1099511627776 < ((795141773328 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7238820644207313549234293327298941364492374228084353994846617189064490657624861398184716232672503054279351386204875116805011451827273500214273807355298695048220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G025082F00AtanPositive.lo) = N3.frac (795141773328) 1099511627776 := root129_rdn_cert (795141773328 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((795141773330 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7519538310698123257594357060593112579799435297881823694337428333294268385193509764620540097041938104944141304345747803552602862886019699461360900812351334257545094519718936575 rfl
  have hInt17 : (10663239573377346627260384552159442553215100862901378721808091094814286304589561416458366758819420443864059200948464739974865198666013894010296028431881540124879399174694795051 : Int) * 1099511627776 ≤ (795141773330 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7225449682570047795880055928766807801360428798519161649890057634294766300711346767851150033840097170942027764306846536308416269224921053547357451713992857742454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G025082F00AtanPositive.hi) = N3.frac (795141773330) 1099511627776 := root129_rup_cert (795141773330 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G025082F00AtanValue.lo = N3.frac (49696360833) (68719476736) := by simp only [q11EdgeS005G025082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G025082F00AtanValue.hi = N3.frac (397570886665) (549755813888) := by simp only [q11EdgeS005G025082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (795141773328 : Int) * 68719476736 = (49696360833 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G025082F00AtanPositive.lo) = q11EdgeS005G025082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (795141773330 : Int) * 549755813888 = (397570886665 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G025082F00AtanPositive.hi) = q11EdgeS005G025082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G025082F00 : EV := ⟨⟨((-132948714567 : Rat) / 1099511627776), ((-33237178641 : Rat) / 274877906944)⟩, ⟨((-83698143 : Rat) / 34359738368), ((-2678340575 : Rat) / 1099511627776)⟩, ⟨((49696360833 : Rat) / 68719476736), ((397570886665 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G025082F00AtU_exact : edge q11EdgeS005G025082F00U q11EdgeS005G025082Y = q11EdgeS005G025082F00 := by
  refine q11Edge082_exact q11EdgeS005G025082F00U q11EdgeS005G025082Y q11EdgeS005G025082F00LogArgument q11EdgeS005G025082F00AtanArgument q11EdgeS005G025082F00LogValue q11EdgeS005G025082F00AtanValue q11EdgeS005G025082F00
    q11EdgeS005G025082F00LogArgument_exact q11EdgeS005G025082F00AtanArgument_exact q11EdgeS005G025082F00LogValue_exact q11EdgeS005G025082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F00U = N3.frac (27190444212972803155581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 41187662129710700845000 ≤ (27190444212972803155581 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G025082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082F00LogValue.lo = N3.frac (-83698143) (17179869184) := by simp only [q11EdgeS005G025082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082F00LogValue.hi = N3.frac (-2678340575) (549755813888) := by simp only [q11EdgeS005G025082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-83698143 : Int) * (34359738368 : Int) = (-83698143 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.lo) = N3.frac (-83698143) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-2678340575 : Int) * (1099511627776 : Int) = (-2678340575 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.hi) = N3.frac (-2678340575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082F00AtanValue.lo = N3.frac (49696360833) (68719476736) := by simp only [q11EdgeS005G025082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082F00AtanValue.hi = N3.frac (397570886665) (549755813888) := by simp only [q11EdgeS005G025082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-83698143 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-34443436511 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.lo) - (1 : Rat)) = N3.frac (-34443436511) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1415197294766441360564116520960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (27190444212972803155581 : Int) * (-34443436511 : Int) * (1415197294766441360564116520960000 : Int) = (-936532338955416108058954628817891 : Int) * 41187662129710700845000 * 34359738368 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.lo) - (1 : Rat))) = N3.frac (-936532338955416108058954628817891) (1415197294766441360564116520960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4422491546145129251762864128 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (49696360833 : Int) * (4422491546145129251762864128 : Int) = (2391912901408648660266328125 : Int) * 8237532425942140169 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082F00AtanValue.lo) = N3.frac (2391912901408648660266328125) (4422491546145129251762864128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1415197294766441360564116520960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4422491546145129251762864128 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1415197294766441360564116520960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-936532338955416108058954628817891 : Int) * 4422491546145129251762864128 + (2391912901408648660266328125 : Int) * 1415197294766441360564116520960000) * (1415197294766441360564116520960000 : Int) = (-171120210504648536773729628817891 : Int) * 1415197294766441360564116520960000 * 4422491546145129251762864128 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F00AtanValue.lo)) = N3.frac (-171120210504648536773729628817891) (1415197294766441360564116520960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-2678340575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1102189968351 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1102189968351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (27190444212972803155581 : Int) * (-1102189968351 : Int) * (45286313432526123538051728670720000 : Int) = (-29969034846546125013673575319016931 : Int) * 41187662129710700845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.hi) - (1 : Rat))) = N3.frac (-29969034846546125013673575319016931) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (397570886665 : Int) * (35379932369161034014102913024 : Int) = (19135303211317319826526953125 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082F00AtanValue.hi) = N3.frac (19135303211317319826526953125) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-29969034846546125013673575319016931 : Int) * 35379932369161034014102913024 + (19135303211317319826526953125 : Int) * 45286313432526123538051728670720000) * (45286313432526123538051728670720000 : Int) = (-5475846736059955635719075319016931 : Int) * 45286313432526123538051728670720000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F00AtanValue.hi)) = N3.frac (-5475846736059955635719075319016931) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1415197294766441360564116520960000 : Nat) := by decide +kernel
  have hInt79 : (-132948714567 : Int) * 1415197294766441360564116520960000 ≤ (-171120210504648536773729628817891 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-171120210504648536773729628817891 : Int) * 1099511627776 < ((-132948714567 : Int)+1) * 1415197294766441360564116520960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F00AtanValue.lo))) = N3.frac (-132948714567) 1099511627776 := root129_rdn_cert (-132948714567 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (45286313432526123538051728670720000 : Nat) := by decide +kernel
  have hInt83 : ((-132948714564 : Int)-1) * 45286313432526123538051728670720000 < (-5475846736059955635719075319016931 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-5475846736059955635719075319016931 : Int) * 1099511627776 ≤ (-132948714564 : Int) * 45286313432526123538051728670720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F00AtanValue.hi))) = N3.frac (-132948714564) 1099511627776 := root129_rup_cert (-132948714564 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082F00.g.lo = N3.frac (-132948714567) (1099511627776) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-132948714567 : Int) * 1099511627776 = (-132948714567 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F00AtanValue.lo))) = q11EdgeS005G025082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082F00.g.hi = N3.frac (-33237178641) (274877906944) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-132948714564 : Int) * 274877906944 = (-33237178641 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F00AtanValue.hi))) = q11EdgeS005G025082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082F00.l.lo = N3.frac (-83698143) (34359738368) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-83698143 : Int) * 34359738368 = (-83698143 : Int) * 34359738368 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.lo) = q11EdgeS005G025082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082F00.l.hi = N3.frac (-2678340575) (1099511627776) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-2678340575 : Int) * 1099511627776 = (-2678340575 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F00LogValue.hi) = q11EdgeS005G025082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082F00.a.lo = N3.frac (49696360833) (68719476736) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (49696360833 : Int) * 68719476736 = (49696360833 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082F00AtanValue.lo = q11EdgeS005G025082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082F00.a.hi = N3.frac (397570886665) (549755813888) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (397570886665 : Int) * 549755813888 = (397570886665 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082F00AtanValue.hi = q11EdgeS005G025082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082F00_exact : edge (q11EdgeS005G025082X + frequencyEdge 0) q11EdgeS005G025082Y = q11EdgeS005G025082F00 := by
  rw [q11EdgeS005G025082F00U_exact]
  exact q11EdgeS005G025082F00AtU_exact

end Li2Lean.P0.Q11Data
end
