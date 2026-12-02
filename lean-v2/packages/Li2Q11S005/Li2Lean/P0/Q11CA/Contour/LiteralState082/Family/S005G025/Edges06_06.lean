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

def q11EdgeS005G025082P06U : Rat := ((-34591048981593248111919 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082P06LogArgument : Rat := ((2145399264519062718862226241131373458349862561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082P06AtanArgument : Rat := ((-34591048981593248111919 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082P06U_exact : q11EdgeS005G025082X - pinnedEdge 6 = q11EdgeS005G025082P06U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 32 - (32 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (-34591048981593248111919 : Int) * 41187662129710700845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - pinnedEdge 6) = N3.frac (-34591048981593248111919) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082P06U = N3.frac (-34591048981593248111919) (41187662129710700845000) := by simp only [q11EdgeS005G025082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-34591048981593248111919 : Int) * 41187662129710700845000 = (-34591048981593248111919 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - pinnedEdge 6) = q11EdgeS005G025082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082P06LogArgument_exact : q11EdgeS005G025082P06U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082P06LogArgument := by
  have hBridge1 : q11EdgeS005G025082P06U = N3.frac (-34591048981593248111919) (41187662129710700845000) := by simp only [q11EdgeS005G025082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34591048981593248111919 : Int) * (-34591048981593248111919 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (1196540669646983287355903741131373458349862561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P06U * q11EdgeS005G025082P06U) = N3.frac (1196540669646983287355903741131373458349862561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06U ^ 2) = (q11EdgeS005G025082P06U * q11EdgeS005G025082P06U) := pow_two q11EdgeS005G025082P06U
  have hBridge8 : (q11EdgeS005G025082P06U ^ 2) = N3.frac (1196540669646983287355903741131373458349862561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1196540669646983287355903741131373458349862561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (2145399264519062718862226241131373458349862561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082P06U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (2145399264519062718862226241131373458349862561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082P06LogArgument = N3.frac (2145399264519062718862226241131373458349862561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2145399264519062718862226241131373458349862561 : Int) * 1696423511711205025198814693701083714025000000 = (2145399264519062718862226241131373458349862561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082P06U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082P06AtanArgument_exact : q11EdgeS005G025082P06U / q11EdgeS005G025082Y = q11EdgeS005G025082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G025082P06U = N3.frac (-34591048981593248111919) (41187662129710700845000) := by simp only [q11EdgeS005G025082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34591048981593248111919 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (-34591048981593248111919 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P06U / q11EdgeS005G025082Y) = N3.frac (-34591048981593248111919) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082P06AtanArgument = N3.frac (-34591048981593248111919) (30803548413650000000000) := by simp only [q11EdgeS005G025082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-34591048981593248111919 : Int) * 30803548413650000000000 = (-34591048981593248111919 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P06U / q11EdgeS005G025082Y) = q11EdgeS005G025082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082P06LogK : Int := 0
def q11EdgeS005G025082P06LogDown : Rat := ((1390508573641 : Rat) / 1099511627776)
def q11EdgeS005G025082P06LogUp : Rat := ((695254286821 : Rat) / 549755813888)
def q11EdgeS005G025082P06LogY : Rat := ((290996945865 : Rat) / 2490020201417)
theorem q11EdgeS005G025082P06LogK_exact : logRed q11EdgeS005G025082P06LogArgument = q11EdgeS005G025082P06LogK := by
  have hBridge1 : q11EdgeS005G025082P06LogArgument = N3.frac (2145399264519062718862226241131373458349862561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (280880117916704537934363036922877774006035041 : Int) * 2145399264519062718862226241131373458349862561 + (-355217900622395211962379636386199834729024116 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082P06LogArgument.num = (2145399264519062718862226241131373458349862561 : Int) ∧ q11EdgeS005G025082P06LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (280880117916704537934363036922877774006035041) (-355217900622395211962379636386199834729024116) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2145399264519062718862226241131373458349862561 := by decide +kernel
  have hInt6 : (2145399264519062718862226241131373458349862561 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2145399264519062718862226241131373458349862561 = 150 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2145399264519062718862226241131373458349862561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (2145399264519062718862226241131373458349862561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P06LogArgument / pow2z (0 : Int)) = N3.frac (2145399264519062718862226241131373458349862561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2145399264519062718862226241131373458349862561 : Int) * 3 ≤ (4 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G025082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1696423511711205025198814693701083714025000000 ≤ (2145399264519062718862226241131373458349862561 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 150 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2145399264519062718862226241131373458349862561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G025082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G025082P06LogDown_exact : rdn (q11EdgeS005G025082P06LogArgument / pow2z q11EdgeS005G025082P06LogK) = q11EdgeS005G025082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P06LogArgument = N3.frac (2145399264519062718862226241131373458349862561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2145399264519062718862226241131373458349862561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (2145399264519062718862226241131373458349862561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P06LogArgument / pow2z q11EdgeS005G025082P06LogK) = N3.frac (2145399264519062718862226241131373458349862561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1696423511711205025198814693701083714025000000 : Nat) := by decide +kernel
  have hInt17 : (1390508573641 : Int) * 1696423511711205025198814693701083714025000000 ≤ (2145399264519062718862226241131373458349862561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2145399264519062718862226241131373458349862561 : Int) * 1099511627776 < ((1390508573641 : Int)+1) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082P06LogArgument / pow2z q11EdgeS005G025082P06LogK)) = N3.frac (1390508573641) 1099511627776 := root129_rdn_cert (1390508573641 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P06LogDown = N3.frac (1390508573641) (1099511627776) := by simp only [q11EdgeS005G025082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1390508573641 : Int) * 1099511627776 = (1390508573641 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082P06LogArgument / pow2z q11EdgeS005G025082P06LogK)) = q11EdgeS005G025082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P06LogUp_exact : rup (q11EdgeS005G025082P06LogArgument / pow2z q11EdgeS005G025082P06LogK) = q11EdgeS005G025082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P06LogArgument = N3.frac (2145399264519062718862226241131373458349862561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2145399264519062718862226241131373458349862561 : Int) * 1 * (1696423511711205025198814693701083714025000000 : Int) = (2145399264519062718862226241131373458349862561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P06LogArgument / pow2z q11EdgeS005G025082P06LogK) = N3.frac (2145399264519062718862226241131373458349862561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1696423511711205025198814693701083714025000000 : Nat) := by decide +kernel
  have hInt17 : ((1390508573642 : Int)-1) * 1696423511711205025198814693701083714025000000 < (2145399264519062718862226241131373458349862561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2145399264519062718862226241131373458349862561 : Int) * 1099511627776 ≤ (1390508573642 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082P06LogArgument / pow2z q11EdgeS005G025082P06LogK)) = N3.frac (1390508573642) 1099511627776 := root129_rup_cert (1390508573642 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P06LogUp = N3.frac (695254286821) (549755813888) := by simp only [q11EdgeS005G025082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1390508573642 : Int) * 549755813888 = (695254286821 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082P06LogArgument / pow2z q11EdgeS005G025082P06LogK)) = q11EdgeS005G025082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P06LogY_exact : logCoordinate q11EdgeS005G025082P06LogDown = q11EdgeS005G025082P06LogY := by
  have hBridge1 : q11EdgeS005G025082P06LogDown = N3.frac (1390508573641) (1099511627776) := by simp only [q11EdgeS005G025082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1390508573641 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (290996945865 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082P06LogDown - (1 : Rat)) = N3.frac (290996945865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1390508573641 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2490020201417 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P06LogDown + (1 : Rat)) = N3.frac (2490020201417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (290996945865 : Int) * 1099511627776 * (2490020201417 : Int) = (290996945865 : Int) * 1099511627776 * (2490020201417 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082P06LogDown - (1 : Rat)) / (q11EdgeS005G025082P06LogDown + (1 : Rat))) = N3.frac (290996945865) (2490020201417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082P06LogDown = ((q11EdgeS005G025082P06LogDown - (1 : Rat)) / (q11EdgeS005G025082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082P06LogDown = N3.frac (290996945865) (2490020201417) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (290996945865 : Int) * 2490020201417 = (290996945865 : Int) * 2490020201417 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082P06LogDown = q11EdgeS005G025082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082P06LogH0 : Rat := ((101253563262588332491852248904194963042394890189400576177690807823207302697185371240469170426380453570902612075070250188685764 : Rat) / 100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939)
def q11EdgeS005G025082P06LogH1 : Rat := ((16390597155131994595506491686390713747125713889167626994530885555778117263297203885037868537460904491 : Rat) / 48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353)
def q11EdgeS005G025082P06LogH2 : Rat := ((2647714407123117813685069580080367452766916660756867343567539022606453057184 : Rat) / 13109312388703323645468860249967940605948858291672545173448141313358720500295)
def q11EdgeS005G025082P06LogH3 : Rat := ((61058494913817063305808671417320734301702001858033 : Rat) / 422867362755252139536136469300569732454427914999531)
def q11EdgeS005G025082P06LogH4 : Rat := ((68964319640637149402270804 : Rat) / 613819859743010967631981011)
def q11EdgeS005G025082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P06LogP1 : Rat := ((84679222502757740598225 : Rat) / 6200200603464757248807889)
def q11EdgeS005G025082P06LogP2 : Rat := ((7170570723671552909436360893332098380873150625 : Rat) / 38442487523204739957830588118233612041311628636321)
def q11EdgeS005G025082P06LogP3 : Rat := ((607198353781544019735796613165651294323391922452852738802428032640625 : Rat) / 238351134340060429917615640908508011017251968939500821335420751151976736369)
def q11EdgeS005G025082P06LogP4 : Rat := ((51417084503175577992150663016950982267861863667516999215621449837475584466879367013937890625 : Rat) / 1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041)
def q11EdgeS005G025082P06LogP5 : Rat := ((4353958739087501706740202042499197212836526137921212742214055948477428608228363547363930664702965472905182119140625 : Rat) / 9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449)
def q11EdgeS005G025082P06LogP6 : Rat := ((368689840835017092771961452099110410152503155955906115508500880374199596706392691386084989677475498963021015964911550130003940410400390625 : Rat) / 56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161)
theorem q11EdgeS005G025082P06LogH6_exact : hsum (q11EdgeS005G025082P06LogY ^ 2) 6 0 = q11EdgeS005G025082P06LogH6 := by
  have hBridge1 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge8 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082P06LogH5_exact : hsum (q11EdgeS005G025082P06LogY ^ 2) 5 1 = q11EdgeS005G025082P06LogH5 := by
  have hBridge1 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge8 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (84679222502757740598225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6200200603464757248807889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH6)) = q11EdgeS005G025082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 5 0 q11EdgeS005G025082P06LogH6 q11EdgeS005G025082P06LogH5 q11EdgeS005G025082P06LogH6_exact hBridge32
theorem q11EdgeS005G025082P06LogH4_exact : hsum (q11EdgeS005G025082P06LogY ^ 2) 4 2 = q11EdgeS005G025082P06LogH4 := by
  have hBridge1 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge8 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P06LogH4 = N3.frac (68964319640637149402270804) (613819859743010967631981011) := by simp only [q11EdgeS005G025082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68202206638112329736886779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (84679222502757740598225 : Int) * (1 : Int) * (68202206638112329736886779 : Int) = (84679222502757740598225 : Int) * 6200200603464757248807889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH5) = N3.frac (84679222502757740598225) (68202206638112329736886779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68202206638112329736886779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (613819859743010967631981011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68202206638112329736886779 + (84679222502757740598225 : Int) * 9) * (613819859743010967631981011 : Int) = (68964319640637149402270804 : Int) * 9 * 68202206638112329736886779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH5)) = N3.frac (68964319640637149402270804) (613819859743010967631981011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (613819859743010967631981011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (613819859743010967631981011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68964319640637149402270804 : Int) * 613819859743010967631981011 = (68964319640637149402270804 : Int) * 613819859743010967631981011 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH5)) = q11EdgeS005G025082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 4 1 q11EdgeS005G025082P06LogH5 q11EdgeS005G025082P06LogH4 q11EdgeS005G025082P06LogH5_exact hBridge32
theorem q11EdgeS005G025082P06LogH3_exact : hsum (q11EdgeS005G025082P06LogY ^ 2) 3 3 = q11EdgeS005G025082P06LogH3 := by
  have hBridge1 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge8 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P06LogH3 = N3.frac (61058494913817063305808671417320734301702001858033) (422867362755252139536136469300569732454427914999531) := by simp only [q11EdgeS005G025082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P06LogH4 = N3.frac (68964319640637149402270804) (613819859743010967631981011) := by simp only [q11EdgeS005G025082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (613819859743010967631981011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (422867362755252139536136469300569732454427914999531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (84679222502757740598225 : Int) * (68964319640637149402270804 : Int) * (422867362755252139536136469300569732454427914999531 : Int) = (648871663066757657789175802953629665355156858100 : Int) * 6200200603464757248807889 * 613819859743010967631981011 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH4) = N3.frac (648871663066757657789175802953629665355156858100) (422867362755252139536136469300569732454427914999531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (422867362755252139536136469300569732454427914999531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (422867362755252139536136469300569732454427914999531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 422867362755252139536136469300569732454427914999531 + (648871663066757657789175802953629665355156858100 : Int) * 7) * (422867362755252139536136469300569732454427914999531 : Int) = (61058494913817063305808671417320734301702001858033 : Int) * 7 * 422867362755252139536136469300569732454427914999531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH4)) = N3.frac (61058494913817063305808671417320734301702001858033) (422867362755252139536136469300569732454427914999531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422867362755252139536136469300569732454427914999531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (422867362755252139536136469300569732454427914999531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (61058494913817063305808671417320734301702001858033 : Int) * 422867362755252139536136469300569732454427914999531 = (61058494913817063305808671417320734301702001858033 : Int) * 422867362755252139536136469300569732454427914999531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH4)) = q11EdgeS005G025082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 3 2 q11EdgeS005G025082P06LogH4 q11EdgeS005G025082P06LogH3 q11EdgeS005G025082P06LogH4_exact hBridge32
theorem q11EdgeS005G025082P06LogH2_exact : hsum (q11EdgeS005G025082P06LogY ^ 2) 2 4 = q11EdgeS005G025082P06LogH2 := by
  have hBridge1 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge8 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P06LogH2 = N3.frac (2647714407123117813685069580080367452766916660756867343567539022606453057184) (13109312388703323645468860249967940605948858291672545173448141313358720500295) := by simp only [q11EdgeS005G025082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P06LogH3 = N3.frac (61058494913817063305808671417320734301702001858033) (422867362755252139536136469300569732454427914999531) := by simp only [q11EdgeS005G025082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (422867362755252139536136469300569732454427914999531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2621862477740664729093772049993588121189771658334509034689628262671744100059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (84679222502757740598225 : Int) * (61058494913817063305808671417320734301702001858033 : Int) * (2621862477740664729093772049993588121189771658334509034689628262671744100059 : Int) = (5170385876490616918259506017355866315429000484471661775582151986941791425 : Int) * 6200200603464757248807889 * 422867362755252139536136469300569732454427914999531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH3) = N3.frac (5170385876490616918259506017355866315429000484471661775582151986941791425) (2621862477740664729093772049993588121189771658334509034689628262671744100059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2621862477740664729093772049993588121189771658334509034689628262671744100059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13109312388703323645468860249967940605948858291672545173448141313358720500295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2621862477740664729093772049993588121189771658334509034689628262671744100059 + (5170385876490616918259506017355866315429000484471661775582151986941791425 : Int) * 5) * (13109312388703323645468860249967940605948858291672545173448141313358720500295 : Int) = (2647714407123117813685069580080367452766916660756867343567539022606453057184 : Int) * 5 * 2621862477740664729093772049993588121189771658334509034689628262671744100059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH3)) = N3.frac (2647714407123117813685069580080367452766916660756867343567539022606453057184) (13109312388703323645468860249967940605948858291672545173448141313358720500295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13109312388703323645468860249967940605948858291672545173448141313358720500295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13109312388703323645468860249967940605948858291672545173448141313358720500295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2647714407123117813685069580080367452766916660756867343567539022606453057184 : Int) * 13109312388703323645468860249967940605948858291672545173448141313358720500295 = (2647714407123117813685069580080367452766916660756867343567539022606453057184 : Int) * 13109312388703323645468860249967940605948858291672545173448141313358720500295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH3)) = q11EdgeS005G025082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 2 3 q11EdgeS005G025082P06LogH3 q11EdgeS005G025082P06LogH2 q11EdgeS005G025082P06LogH3_exact hBridge32
theorem q11EdgeS005G025082P06LogH1_exact : hsum (q11EdgeS005G025082P06LogY ^ 2) 1 5 = q11EdgeS005G025082P06LogH1 := by
  have hBridge1 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge8 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P06LogH1 = N3.frac (16390597155131994595506491686390713747125713889167626994530885555778117263297203885037868537460904491) (48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353) := by simp only [q11EdgeS005G025082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P06LogH2 = N3.frac (2647714407123117813685069580080367452766916660756867343567539022606453057184) (13109312388703323645468860249967940605948858291672545173448141313358720500295) := by simp only [q11EdgeS005G025082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13109312388703323645468860249967940605948858291672545173448141313358720500295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16256073316689273122855423560378506134351636153984851567907407189736886495276214138382270146884565451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (84679222502757740598225 : Int) * (2647714407123117813685069580080367452766916660756867343567539022606453057184 : Int) * (16256073316689273122855423560378506134351636153984851567907407189736886495276214138382270146884565451 : Int) = (44841279480907157550356042004069204258025911727591808874492788680410256006996582218532796858779680 : Int) * 6200200603464757248807889 * 13109312388703323645468860249967940605948858291672545173448141313358720500295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH2) = N3.frac (44841279480907157550356042004069204258025911727591808874492788680410256006996582218532796858779680) (16256073316689273122855423560378506134351636153984851567907407189736886495276214138382270146884565451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16256073316689273122855423560378506134351636153984851567907407189736886495276214138382270146884565451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16256073316689273122855423560378506134351636153984851567907407189736886495276214138382270146884565451 + (44841279480907157550356042004069204258025911727591808874492788680410256006996582218532796858779680 : Int) * 3) * (48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353 : Int) = (16390597155131994595506491686390713747125713889167626994530885555778117263297203885037868537460904491 : Int) * 3 * 16256073316689273122855423560378506134351636153984851567907407189736886495276214138382270146884565451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH2)) = N3.frac (16390597155131994595506491686390713747125713889167626994530885555778117263297203885037868537460904491) (48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16390597155131994595506491686390713747125713889167626994530885555778117263297203885037868537460904491 : Int) * 48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353 = (16390597155131994595506491686390713747125713889167626994530885555778117263297203885037868537460904491 : Int) * 48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH2)) = q11EdgeS005G025082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 1 4 q11EdgeS005G025082P06LogH2 q11EdgeS005G025082P06LogH1 q11EdgeS005G025082P06LogH2_exact hBridge32
theorem q11EdgeS005G025082P06LogH0_exact : hsum (q11EdgeS005G025082P06LogY ^ 2) 0 6 = q11EdgeS005G025082P06LogH0 := by
  have hBridge1 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge8 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P06LogH0 = N3.frac (101253563262588332491852248904194963042394890189400576177690807823207302697185371240469170426380453570902612075070250188685764) (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939) := by simp only [q11EdgeS005G025082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P06LogH1 = N3.frac (16390597155131994595506491686390713747125713889167626994530885555778117263297203885037868537460904491) (48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353) := by simp only [q11EdgeS005G025082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (84679222502757740598225 : Int) * (16390597155131994595506491686390713747125713889167626994530885555778117263297203885037868537460904491 : Int) * (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 : Int) = (462647674484163400808516799870309670202255059304083007887293488038324205168555189372011840562431880717304862691186643042825 : Int) * 6200200603464757248807889 * 48768219950067819368566270681135518403054908461954554703722221569210659485828642415146810440653696353 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH1) = N3.frac (462647674484163400808516799870309670202255059304083007887293488038324205168555189372011840562431880717304862691186643042825) (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 + (462647674484163400808516799870309670202255059304083007887293488038324205168555189372011840562431880717304862691186643042825 : Int) * 1) * (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 : Int) = (101253563262588332491852248904194963042394890189400576177690807823207302697185371240469170426380453570902612075070250188685764 : Int) * 1 * 100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH1)) = N3.frac (101253563262588332491852248904194963042394890189400576177690807823207302697185371240469170426380453570902612075070250188685764) (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (101253563262588332491852248904194963042394890189400576177690807823207302697185371240469170426380453570902612075070250188685764 : Int) * 100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 = (101253563262588332491852248904194963042394890189400576177690807823207302697185371240469170426380453570902612075070250188685764 : Int) * 100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P06LogY ^ 2) * q11EdgeS005G025082P06LogH1)) = q11EdgeS005G025082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 0 5 q11EdgeS005G025082P06LogH1 q11EdgeS005G025082P06LogH0 q11EdgeS005G025082P06LogH1_exact hBridge32
theorem q11EdgeS005G025082P06LogP0_exact : (q11EdgeS005G025082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P06LogP0 := by
  have hBridge1 : q11EdgeS005G025082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082P06LogP1_exact : (q11EdgeS005G025082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P06LogP1 := by
  have hBridge1 : q11EdgeS005G025082P06LogP1 = N3.frac (84679222502757740598225) (6200200603464757248807889) := by simp only [q11EdgeS005G025082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge10 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (84679222502757740598225 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 1 * 6200200603464757248807889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P06LogP0 * (q11EdgeS005G025082P06LogY ^ 2)) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (84679222502757740598225 : Int) * 6200200603464757248807889 = (84679222502757740598225 : Int) * 6200200603464757248807889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P06LogP0 * (q11EdgeS005G025082P06LogY ^ 2)) = q11EdgeS005G025082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 0 q11EdgeS005G025082P06LogP0 q11EdgeS005G025082P06LogP1 q11EdgeS005G025082P06LogP0_exact hBridge19
theorem q11EdgeS005G025082P06LogP2_exact : (q11EdgeS005G025082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P06LogP2 := by
  have hBridge1 : q11EdgeS005G025082P06LogP2 = N3.frac (7170570723671552909436360893332098380873150625) (38442487523204739957830588118233612041311628636321) := by simp only [q11EdgeS005G025082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P06LogP1 = N3.frac (84679222502757740598225) (6200200603464757248807889) := by simp only [q11EdgeS005G025082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge10 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge9.trans hBridge8
  have hInt11 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38442487523204739957830588118233612041311628636321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84679222502757740598225 : Int) * (84679222502757740598225 : Int) * (38442487523204739957830588118233612041311628636321 : Int) = (7170570723671552909436360893332098380873150625 : Int) * 6200200603464757248807889 * 6200200603464757248807889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P06LogP1 * (q11EdgeS005G025082P06LogY ^ 2)) = N3.frac (7170570723671552909436360893332098380873150625) (38442487523204739957830588118233612041311628636321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38442487523204739957830588118233612041311628636321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38442487523204739957830588118233612041311628636321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7170570723671552909436360893332098380873150625 : Int) * 38442487523204739957830588118233612041311628636321 = (7170570723671552909436360893332098380873150625 : Int) * 38442487523204739957830588118233612041311628636321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P06LogP1 * (q11EdgeS005G025082P06LogY ^ 2)) = q11EdgeS005G025082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 1 q11EdgeS005G025082P06LogP1 q11EdgeS005G025082P06LogP2 q11EdgeS005G025082P06LogP1_exact hBridge19
theorem q11EdgeS005G025082P06LogP3_exact : (q11EdgeS005G025082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P06LogP3 := by
  have hBridge1 : q11EdgeS005G025082P06LogP3 = N3.frac (607198353781544019735796613165651294323391922452852738802428032640625) (238351134340060429917615640908508011017251968939500821335420751151976736369) := by simp only [q11EdgeS005G025082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P06LogP2 = N3.frac (7170570723671552909436360893332098380873150625) (38442487523204739957830588118233612041311628636321) := by simp only [q11EdgeS005G025082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge10 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge9.trans hBridge8
  have hInt11 : (38442487523204739957830588118233612041311628636321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (238351134340060429917615640908508011017251968939500821335420751151976736369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7170570723671552909436360893332098380873150625 : Int) * (84679222502757740598225 : Int) * (238351134340060429917615640908508011017251968939500821335420751151976736369 : Int) = (607198353781544019735796613165651294323391922452852738802428032640625 : Int) * 38442487523204739957830588118233612041311628636321 * 6200200603464757248807889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P06LogP2 * (q11EdgeS005G025082P06LogY ^ 2)) = N3.frac (607198353781544019735796613165651294323391922452852738802428032640625) (238351134340060429917615640908508011017251968939500821335420751151976736369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (238351134340060429917615640908508011017251968939500821335420751151976736369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (238351134340060429917615640908508011017251968939500821335420751151976736369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (607198353781544019735796613165651294323391922452852738802428032640625 : Int) * 238351134340060429917615640908508011017251968939500821335420751151976736369 = (607198353781544019735796613165651294323391922452852738802428032640625 : Int) * 238351134340060429917615640908508011017251968939500821335420751151976736369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P06LogP2 * (q11EdgeS005G025082P06LogY ^ 2)) = q11EdgeS005G025082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 2 q11EdgeS005G025082P06LogP2 q11EdgeS005G025082P06LogP3 q11EdgeS005G025082P06LogP2_exact hBridge19
theorem q11EdgeS005G025082P06LogP4_exact : (q11EdgeS005G025082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P06LogP4 := by
  have hBridge1 : q11EdgeS005G025082P06LogP4 = N3.frac (51417084503175577992150663016950982267861863667516999215621449837475584466879367013937890625) (1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041) := by simp only [q11EdgeS005G025082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P06LogP3 = N3.frac (607198353781544019735796613165651294323391922452852738802428032640625) (238351134340060429917615640908508011017251968939500821335420751151976736369) := by simp only [q11EdgeS005G025082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge10 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge9.trans hBridge8
  have hInt11 : (238351134340060429917615640908508011017251968939500821335420751151976736369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (607198353781544019735796613165651294323391922452852738802428032640625 : Int) * (84679222502757740598225 : Int) * (1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041 : Int) = (51417084503175577992150663016950982267861863667516999215621449837475584466879367013937890625 : Int) * 238351134340060429917615640908508011017251968939500821335420751151976736369 * 6200200603464757248807889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P06LogP3 * (q11EdgeS005G025082P06LogY ^ 2)) = N3.frac (51417084503175577992150663016950982267861863667516999215621449837475584466879367013937890625) (1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (51417084503175577992150663016950982267861863667516999215621449837475584466879367013937890625 : Int) * 1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041 = (51417084503175577992150663016950982267861863667516999215621449837475584466879367013937890625 : Int) * 1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P06LogP3 * (q11EdgeS005G025082P06LogY ^ 2)) = q11EdgeS005G025082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 3 q11EdgeS005G025082P06LogP3 q11EdgeS005G025082P06LogP4 q11EdgeS005G025082P06LogP3_exact hBridge19
theorem q11EdgeS005G025082P06LogP5_exact : (q11EdgeS005G025082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P06LogP5 := by
  have hBridge1 : q11EdgeS005G025082P06LogP5 = N3.frac (4353958739087501706740202042499197212836526137921212742214055948477428608228363547363930664702965472905182119140625) (9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449) := by simp only [q11EdgeS005G025082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P06LogP4 = N3.frac (51417084503175577992150663016950982267861863667516999215621449837475584466879367013937890625) (1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041) := by simp only [q11EdgeS005G025082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge10 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge9.trans hBridge8
  have hInt11 : (1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51417084503175577992150663016950982267861863667516999215621449837475584466879367013937890625 : Int) * (84679222502757740598225 : Int) * (9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449 : Int) = (4353958739087501706740202042499197212836526137921212742214055948477428608228363547363930664702965472905182119140625 : Int) * 1477824846971752102077765778216227830395603286725895597082491562703353317752383103489297286080415041 * 6200200603464757248807889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P06LogP4 * (q11EdgeS005G025082P06LogY ^ 2)) = N3.frac (4353958739087501706740202042499197212836526137921212742214055948477428608228363547363930664702965472905182119140625) (9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4353958739087501706740202042499197212836526137921212742214055948477428608228363547363930664702965472905182119140625 : Int) * 9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449 = (4353958739087501706740202042499197212836526137921212742214055948477428608228363547363930664702965472905182119140625 : Int) * 9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P06LogP4 * (q11EdgeS005G025082P06LogY ^ 2)) = q11EdgeS005G025082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 4 q11EdgeS005G025082P06LogP4 q11EdgeS005G025082P06LogP5 q11EdgeS005G025082P06LogP4_exact hBridge19
theorem q11EdgeS005G025082P06LogP6_exact : (q11EdgeS005G025082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P06LogP6 := by
  have hBridge1 : q11EdgeS005G025082P06LogP6 = N3.frac (368689840835017092771961452099110410152503155955906115508500880374199596706392691386084989677475498963021015964911550130003940410400390625) (56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161) := by simp only [q11EdgeS005G025082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P06LogP5 = N3.frac (4353958739087501706740202042499197212836526137921212742214055948477428608228363547363930664702965472905182119140625) (9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449) := by simp only [q11EdgeS005G025082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge10 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge9.trans hBridge8
  have hInt11 : (9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4353958739087501706740202042499197212836526137921212742214055948477428608228363547363930664702965472905182119140625 : Int) * (84679222502757740598225 : Int) * (56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161 : Int) = (368689840835017092771961452099110410152503155955906115508500880374199596706392691386084989677475498963021015964911550130003940410400390625 : Int) * 9162810508009469917367612009484059397472057739099681197254864939560816226546983277372468962347092880925937019307187595058449 * 6200200603464757248807889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P06LogP5 * (q11EdgeS005G025082P06LogY ^ 2)) = N3.frac (368689840835017092771961452099110410152503155955906115508500880374199596706392691386084989677475498963021015964911550130003940410400390625) (56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (368689840835017092771961452099110410152503155955906115508500880374199596706392691386084989677475498963021015964911550130003940410400390625 : Int) * 56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161 = (368689840835017092771961452099110410152503155955906115508500880374199596706392691386084989677475498963021015964911550130003940410400390625 : Int) * 56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P06LogP5 * (q11EdgeS005G025082P06LogY ^ 2)) = q11EdgeS005G025082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06LogY ^ 2) 5 q11EdgeS005G025082P06LogP5 q11EdgeS005G025082P06LogP6 q11EdgeS005G025082P06LogP5_exact hBridge19
def q11EdgeS005G025082P06LogPositive : QI := ⟨((258169127993 : Rat) / 1099511627776), ((129084563999 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082P06LogPositive_exact : logPos q11EdgeS005G025082P06LogArgument q11EdgeS005G025082P06LogK = q11EdgeS005G025082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082P06LogArgument q11EdgeS005G025082P06LogK q11EdgeS005G025082P06LogDown q11EdgeS005G025082P06LogUp q11EdgeS005G025082P06LogY q11EdgeS005G025082P06LogH0 q11EdgeS005G025082P06LogP6 q11EdgeS005G025082P06LogPositive
    q11EdgeS005G025082P06LogDown_exact q11EdgeS005G025082P06LogUp_exact q11EdgeS005G025082P06LogY_exact q11EdgeS005G025082P06LogH0_exact q11EdgeS005G025082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P06LogDown = N3.frac (1390508573641) (1099511627776) := by simp only [q11EdgeS005G025082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P06LogUp = N3.frac (695254286821) (549755813888) := by simp only [q11EdgeS005G025082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P06LogY = N3.frac (290996945865) (2490020201417) := by simp only [q11EdgeS005G025082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082P06LogH0 = N3.frac (101253563262588332491852248904194963042394890189400576177690807823207302697185371240469170426380453570902612075070250188685764) (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939) := by simp only [q11EdgeS005G025082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P06LogP6 = N3.frac (368689840835017092771961452099110410152503155955906115508500880374199596706392691386084989677475498963021015964911550130003940410400390625) (56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161) := by simp only [q11EdgeS005G025082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1390508573641 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2490020201417 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2490020201417 ≤ (290996945865 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G025082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (290996945865 : Int) * (101253563262588332491852248904194963042394890189400576177690807823207302697185371240469170426380453570902612075070250188685764 : Int) * (250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 : Int) = (29464477667361769769912149427952527231853461560397619062779300624837973953645519962732735083766891815666093345196312910228997302204165860 : Int) * 2490020201417 * 100790915588104169091043732104324653372192635130096493169803514335168978492016816051097158585818021690185307212379063545642939 := by decide +kernel
  have hBridge21 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0) = N3.frac (29464477667361769769912149427952527231853461560397619062779300624837973953645519962732735083766891815666093345196312910228997302204165860) (250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (29464477667361769769912149427952527231853461560397619062779300624837973953645519962732735083766891815666093345196312910228997302204165860 : Int) * (250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 : Int) = (58928955334723539539824298855905054463706923120795238125558601249675947907291039925465470167533783631332186690392625820457994604408331720 : Int) * 1 * 250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) = N3.frac (58928955334723539539824298855905054463706923120795238125558601249675947907291039925465470167533783631332186690392625820457994604408331720) (250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (141461193138590932565078967149837742461356964033171607703114223520887982572650203059684023018567325354380875428943151922047266952292891906933001550735305242196137 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (290996945865 : Int) * (368689840835017092771961452099110410152503155955906115508500880374199596706392691386084989677475498963021015964911550130003940410400390625 : Int) * (141461193138590932565078967149837742461356964033171607703114223520887982572650203059684023018567325354380875428943151922047266952292891906933001550735305242196137 : Int) = (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625 : Int) * 2490020201417 * 56811263241193534314423525169112928199025833113784379010612748628645549849699797183436267067085694694493018991109607870508421015934914635372527304161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) = N3.frac (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625) (141461193138590932565078967149837742461356964033171607703114223520887982572650203059684023018567325354380875428943151922047266952292891906933001550735305242196137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2490020201417 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (290996945865 : Int) * (290996945865 : Int) * (6200200603464757248807889 : Int) = (84679222502757740598225 : Int) * 2490020201417 * 2490020201417 := by decide +kernel
  have hBridge36 : (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) = N3.frac (84679222502757740598225) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G025082P06LogY ^ 2) = (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogY) := pow_two q11EdgeS005G025082P06LogY
  have hBridge38 : (q11EdgeS005G025082P06LogY ^ 2) = N3.frac (84679222502757740598225) (6200200603464757248807889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6200200603464757248807889 - (84679222502757740598225 : Int) * 1) * (6200200603464757248807889 : Int) = (6115521380961999508209664 : Int) * 1 * 6200200603464757248807889 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2)) = N3.frac (6115521380961999508209664) (6200200603464757248807889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (141461193138590932565078967149837742461356964033171607703114223520887982572650203059684023018567325354380875428943151922047266952292891906933001550735305242196137 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6200200603464757248807889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (139529187286619885546020178779041946888806960900630424390092671809871142247469836864207179396144585468241892608209373040823573267959160079161603100325738511859712 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6115521380961999508209664 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625 : Int) * 6200200603464757248807889 * (139529187286619885546020178779041946888806960900630424390092671809871142247469836864207179396144585468241892608209373040823573267959160079161603100325738511859712 : Int) = (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625 : Int) * 141461193138590932565078967149837742461356964033171607703114223520887982572650203059684023018567325354380875428943151922047266952292891906933001550735305242196137 * (6115521380961999508209664 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))) = N3.frac (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625) (139529187286619885546020178779041946888806960900630424390092671809871142247469836864207179396144585468241892608209373040823573267959160079161603100325738511859712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (139529187286619885546020178779041946888806960900630424390092671809871142247469836864207179396144585468241892608209373040823573267959160079161603100325738511859712 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625 : Int) * (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) = (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625 : Int) * 1 * 139529187286619885546020178779041946888806960900630424390092671809871142247469836864207179396144585468241892608209373040823573267959160079161603100325738511859712 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2)))) = N3.frac (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625) (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G025082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G025082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G025082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G025082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((695254286821 : Int) * 1099511627776 - (1390508573641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G025082P06LogUp - q11EdgeS005G025082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1390508573641 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1390508573641 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1390508573641 : Int) = (1 : Int) * 1099511627776 * (1390508573641 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G025082P06LogUp - q11EdgeS005G025082P06LogDown) / q11EdgeS005G025082P06LogDown) = N3.frac (1) (1390508573641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((58928955334723539539824298855905054463706923120795238125558601249675947907291039925465470167533783631332186690392625820457994604408331720 : Int) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 - (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625 : Int) * 250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563) * (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) = (16380967559313461859453928061995828665204896990242346028937614006688196102026361388345313978432811921571579821653546818478237394341258806363801137395388486109015 : Int) * 250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))))) = N3.frac (16380967559313461859453928061995828665204896990242346028937614006688196102026361388345313978432811921571579821653546818478237394341258806363801137395388486109015) (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G025082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((16380967559313461859453928061995828665204896990242346028937614006688196102026361388345313978432811921571579821653546818478237394341258806363801137395388486109015 : Int) * 1 + (0 : Int) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856) * (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) = (16380967559313461859453928061995828665204896990242346028937614006688196102026361388345313978432811921571579821653546818478237394341258806363801137395388486109015 : Int) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))))) + ((q11EdgeS005G025082P06LogK : Rat) * L2.lo)) = N3.frac (16380967559313461859453928061995828665204896990242346028937614006688196102026361388345313978432811921571579821653546818478237394341258806363801137395388486109015) (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6342235785755449343000917217229179404036680040937746563186030536812324647612265312009417245279299339465540573100426047310162421270870912689163777287533568720896 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((58928955334723539539824298855905054463706923120795238125558601249675947907291039925465470167533783631332186690392625820457994604408331720 : Int) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 + (107287617654442935341712149466351622637805907267942464221649667633555800985474986314708225555465421581606090219598667092693990359841968353677978515625 : Int) * 250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563) * (6342235785755449343000917217229179404036680040937746563186030536812324647612265312009417245279299339465540573100426047310162421270870912689163777287533568720896 : Int) = (1489178869048003372251164902970841178557963657774359803952136266830135948844861180937842177369293488425682787710614454447039520775149707916680461282067676649115 : Int) * 250971415933694988129258139625165862646585813593566859921319511547171906671421853230103985385694981248703693437022138605675673141543844563 * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))))) = N3.frac (1489178869048003372251164902970841178557963657774359803952136266830135948844861180937842177369293488425682787710614454447039520775149707916680461282067676649115) (6342235785755449343000917217229179404036680040937746563186030536812324647612265312009417245279299339465540573100426047310162421270870912689163777287533568720896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6342235785755449343000917217229179404036680040937746563186030536812324647612265312009417245279299339465540573100426047310162421270870912689163777287533568720896 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1390508573641 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1489178869048003372251164902970841178557963657774359803952136266830135948844861180937842177369293488425682787710614454447039520775149707916680461282067676649115 : Int) * 1390508573641 + (1 : Int) * 6342235785755449343000917217229179404036680040937746563186030536812324647612265312009417245279299339465540573100426047310162421270870912689163777287533568720896) * (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) = (16380967559578209092955269299821851803081339072632964171348613845355855253916567574191462604848666590220178011001812816201224455755824087150427509772769399027881 : Int) * 6342235785755449343000917217229179404036680040937746563186030536812324647612265312009417245279299339465540573100426047310162421270870912689163777287533568720896 * 1390508573641 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))))) + ((q11EdgeS005G025082P06LogUp - q11EdgeS005G025082P06LogDown) / q11EdgeS005G025082P06LogDown)) = N3.frac (16380967559578209092955269299821851803081339072632964171348613845355855253916567574191462604848666590220178011001812816201224455755824087150427509772769399027881) (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G025082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((16380967559578209092955269299821851803081339072632964171348613845355855253916567574191462604848666590220178011001812816201224455755824087150427509772769399027881 : Int) * 1 + (0 : Int) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856) * (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Int) = (16380967559578209092955269299821851803081339072632964171348613845355855253916567574191462604848666590220178011001812816201224455755824087150427509772769399027881 : Int) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))))) + ((q11EdgeS005G025082P06LogUp - q11EdgeS005G025082P06LogDown) / q11EdgeS005G025082P06LogDown)) + ((q11EdgeS005G025082P06LogK : Rat) * L2.hi)) = N3.frac (16380967559578209092955269299821851803081339072632964171348613845355855253916567574191462604848666590220178011001812816201224455755824087150427509772769399027881) (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Nat) := by decide +kernel
  have hInt113 : (258169127993 : Int) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 ≤ (16380967559313461859453928061995828665204896990242346028937614006688196102026361388345313978432811921571579821653546818478237394341258806363801137395388486109015 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (16380967559313461859453928061995828665204896990242346028937614006688196102026361388345313978432811921571579821653546818478237394341258806363801137395388486109015 : Int) * 1099511627776 < ((258169127993 : Int)+1) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))))) + ((q11EdgeS005G025082P06LogK : Rat) * L2.lo))) = N3.frac (258169127993) 1099511627776 := root129_rdn_cert (258169127993 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 : Nat) := by decide +kernel
  have hInt117 : ((258169127998 : Int)-1) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 < (16380967559578209092955269299821851803081339072632964171348613845355855253916567574191462604848666590220178011001812816201224455755824087150427509772769399027881 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (16380967559578209092955269299821851803081339072632964171348613845355855253916567574191462604848666590220178011001812816201224455755824087150427509772769399027881 : Int) * 1099511627776 ≤ (258169127998 : Int) * 69764593643309942773010089389520973444403480450315212195046335904935571123734918432103589698072292734120946304104686520411786633979580039580801550162869255929856 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))))) + ((q11EdgeS005G025082P06LogUp - q11EdgeS005G025082P06LogDown) / q11EdgeS005G025082P06LogDown)) + ((q11EdgeS005G025082P06LogK : Rat) * L2.hi))) = N3.frac (258169127998) 1099511627776 := root129_rup_cert (258169127998 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G025082P06LogPositive.lo = N3.frac (258169127993) (1099511627776) := by simp only [q11EdgeS005G025082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G025082P06LogPositive.hi = N3.frac (129084563999) (549755813888) := by simp only [q11EdgeS005G025082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (258169127993 : Int) * 1099511627776 = (258169127993 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))))) + ((q11EdgeS005G025082P06LogK : Rat) * L2.lo))) = q11EdgeS005G025082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (258169127998 : Int) * 549755813888 = (129084563999 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P06LogY * q11EdgeS005G025082P06LogP6) / ((1 : Rat) - (q11EdgeS005G025082P06LogY ^ 2))))) + ((q11EdgeS005G025082P06LogUp - q11EdgeS005G025082P06LogDown) / q11EdgeS005G025082P06LogDown)) + ((q11EdgeS005G025082P06LogK : Rat) * L2.hi))) = q11EdgeS005G025082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G025082P06LogValue : QI := ⟨((258169127993 : Rat) / 1099511627776), ((129084563999 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082P06LogValue_exact : logI q11EdgeS005G025082P06LogArgument = q11EdgeS005G025082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082P06LogArgument q11EdgeS005G025082P06LogK q11EdgeS005G025082P06LogPositive q11EdgeS005G025082P06LogValue q11EdgeS005G025082P06LogK_exact q11EdgeS005G025082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P06LogArgument = N3.frac (2145399264519062718862226241131373458349862561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (2145399264519062718862226241131373458349862561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P06LogPositive.lo = N3.frac (258169127993) (1099511627776) := by simp only [q11EdgeS005G025082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082P06LogPositive.hi = N3.frac (129084563999) (549755813888) := by simp only [q11EdgeS005G025082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082P06LogValue.lo = N3.frac (258169127993) (1099511627776) := by simp only [q11EdgeS005G025082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082P06LogValue.hi = N3.frac (129084563999) (549755813888) := by simp only [q11EdgeS005G025082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (258169127993 : Int) * 1099511627776 = (258169127993 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P06LogPositive.lo = q11EdgeS005G025082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (129084563999 : Int) * 549755813888 = (129084563999 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082P06LogPositive.hi = q11EdgeS005G025082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082P06AtanMagnitude : Rat := ((34591048981593248111919 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082P06AtanReduced : Rat := ((30803548413650000000000 : Rat) / 34591048981593248111919)
def q11EdgeS005G025082P06AtanRatio : Rat := ((19441046709820255664243 : Rat) / 230774841167322992447676)
def q11EdgeS005G025082P06AtanDown : Rat := ((92625594737 : Rat) / 1099511627776)
def q11EdgeS005G025082P06AtanUp : Rat := ((46312797369 : Rat) / 549755813888)
def q11EdgeS005G025082P06AtanIndex : Nat := 3
theorem q11EdgeS005G025082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082P06AtanArgument = q11EdgeS005G025082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082P06AtanArgument = N3.frac (-34591048981593248111919) (30803548413650000000000) := by simp only [q11EdgeS005G025082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-34591048981593248111919 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082P06AtanArgument) = N3.frac (34591048981593248111919) (30803548413650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-34591048981593248111919) (30803548413650000000000))
  have hBridge8 : q11EdgeS005G025082P06AtanMagnitude = N3.frac (34591048981593248111919) (30803548413650000000000) := by simp only [q11EdgeS005G025082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34591048981593248111919 : Int) * 30803548413650000000000 = (34591048981593248111919 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082P06AtanArgument) = q11EdgeS005G025082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082P06AtanMagnitude = q11EdgeS005G025082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G025082P06AtanMagnitude = N3.frac (34591048981593248111919) (30803548413650000000000) := by simp only [q11EdgeS005G025082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 30803548413650000000000 < (34591048981593248111919 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34591048981593248111919 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34591048981593248111919 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 30803548413650000000000 * (34591048981593248111919 : Int) = (30803548413650000000000 : Int) * 1 * (34591048981593248111919 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G025082P06AtanMagnitude) = N3.frac (30803548413650000000000) (34591048981593248111919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G025082P06AtanReduced = N3.frac (30803548413650000000000) (34591048981593248111919) := by simp only [q11EdgeS005G025082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (34591048981593248111919 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34591048981593248111919 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (30803548413650000000000 : Int) * 34591048981593248111919 = (30803548413650000000000 : Int) * 34591048981593248111919 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G025082P06AtanMagnitude) = q11EdgeS005G025082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G025082P06AtanIndex_exact : atIdx q11EdgeS005G025082P06AtanReduced = q11EdgeS005G025082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G025082P06AtanReduced = N3.frac (30803548413650000000000) (34591048981593248111919) := by simp only [q11EdgeS005G025082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (34591048981593248111919 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 34591048981593248111919 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (34591048981593248111919 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 34591048981593248111919 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (34591048981593248111919 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 34591048981593248111919 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G025082P06AtanIndex]
theorem q11EdgeS005G025082P06AtanRatio_exact : (q11EdgeS005G025082P06AtanReduced - (q11EdgeS005G025082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082P06AtanReduced * ((q11EdgeS005G025082P06AtanIndex : Rat) / 4)) = q11EdgeS005G025082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G025082P06AtanReduced = N3.frac (30803548413650000000000) (34591048981593248111919) := by simp only [q11EdgeS005G025082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G025082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G025082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34591048981593248111919 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (138364195926372992447676 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((30803548413650000000000 : Int) * 4 - (3 : Int) * 34591048981593248111919) * (138364195926372992447676 : Int) = (19441046709820255664243 : Int) * 34591048981593248111919 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P06AtanReduced - ((q11EdgeS005G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (19441046709820255664243) (138364195926372992447676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34591048981593248111919 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11530349660531082703973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30803548413650000000000 : Int) * (3 : Int) * (11530349660531082703973 : Int) = (7700887103412500000000 : Int) * 34591048981593248111919 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P06AtanReduced * ((q11EdgeS005G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (7700887103412500000000) (11530349660531082703973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11530349660531082703973 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11530349660531082703973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11530349660531082703973 + (7700887103412500000000 : Int) * 1) * (11530349660531082703973 : Int) = (19231236763943582703973 : Int) * 1 * 11530349660531082703973 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082P06AtanReduced * ((q11EdgeS005G025082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19231236763943582703973) (11530349660531082703973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (138364195926372992447676 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11530349660531082703973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (230774841167322992447676 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19231236763943582703973 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (19441046709820255664243 : Int) * 11530349660531082703973 * (230774841167322992447676 : Int) = (19441046709820255664243 : Int) * 138364195926372992447676 * (19231236763943582703973 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082P06AtanReduced - ((q11EdgeS005G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P06AtanReduced * ((q11EdgeS005G025082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19441046709820255664243) (230774841167322992447676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082P06AtanRatio = N3.frac (19441046709820255664243) (230774841167322992447676) := by simp only [q11EdgeS005G025082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (230774841167322992447676 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (230774841167322992447676 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (19441046709820255664243 : Int) * 230774841167322992447676 = (19441046709820255664243 : Int) * 230774841167322992447676 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082P06AtanReduced - ((q11EdgeS005G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P06AtanReduced * ((q11EdgeS005G025082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082P06AtanDown_exact : rdn q11EdgeS005G025082P06AtanRatio = q11EdgeS005G025082P06AtanDown := by
  have hBridge1 : q11EdgeS005G025082P06AtanRatio = N3.frac (19441046709820255664243) (230774841167322992447676) := by simp only [q11EdgeS005G025082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (230774841167322992447676 : Nat) := by decide +kernel
  have hInt3 : (92625594737 : Int) * 230774841167322992447676 ≤ (19441046709820255664243 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (19441046709820255664243 : Int) * 1099511627776 < ((92625594737 : Int)+1) * 230774841167322992447676 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082P06AtanRatio) = N3.frac (92625594737) 1099511627776 := root129_rdn_cert (92625594737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (92625594737 : Int) * 1099511627776 = (92625594737 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082P06AtanRatio) = q11EdgeS005G025082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082P06AtanUp_exact : rup q11EdgeS005G025082P06AtanRatio = q11EdgeS005G025082P06AtanUp := by
  have hBridge1 : q11EdgeS005G025082P06AtanRatio = N3.frac (19441046709820255664243) (230774841167322992447676) := by simp only [q11EdgeS005G025082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (230774841167322992447676 : Nat) := by decide +kernel
  have hInt3 : ((92625594738 : Int)-1) * 230774841167322992447676 < (19441046709820255664243 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (19441046709820255664243 : Int) * 1099511627776 ≤ (92625594738 : Int) * 230774841167322992447676 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082P06AtanRatio) = N3.frac (92625594738) 1099511627776 := root129_rup_cert (92625594738 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P06AtanUp = N3.frac (46312797369) (549755813888) := by simp only [q11EdgeS005G025082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (92625594738 : Int) * 549755813888 = (46312797369 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082P06AtanRatio) = q11EdgeS005G025082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082P06AtanH0 : Rat := ((8926419314114409047129430956464466110602085822265622285710507113359567626492701965898830324454490525392376157930834398203813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G025082P06AtanH1 : Rat := ((2456613029954892753845483797795682970047690513935460922909452318175832544123318150276194732396977083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G025082P06AtanH2 : Rat := ((1218252294270063692381164988983986143130165952379734021104125758353599991013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G025082P06AtanH3 : Rat := ((143894656926452341392202974311475626726957067543679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G025082P06AtanH4 : Rat := ((13220968508557474262875415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G025082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P06AtanP1 : Rat := ((8579500800382962099169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G025082P06AtanP2 : Rat := ((73607833983771887272526889639799926990490561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G025082P06AtanP3 : Rat := ((631518470578227104489862805516510917094311538821400005941640443809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G025082P06AtanP4 : Rat := ((5418113223782523544709095748981000391300798136866575280952210923426510244068523430094721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G025082P06AtanP5 : Rat := ((46484706740007671791565595816677054173443088858435456177189266216971908016601160304688967159144134582665386849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G025082P06AtanP6 : Rat := ((398815578681463093014283163266119787225613169179834980542142089430637967810622405423747997143975592464185692876516363506810486428481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G025082P06AtanH6_exact : hsum (-q11EdgeS005G025082P06AtanDown ^ 2) 6 0 = q11EdgeS005G025082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge8 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (-8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082P06AtanH5_exact : hsum (-q11EdgeS005G025082P06AtanDown ^ 2) 5 1 = q11EdgeS005G025082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge8 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (-8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8579500800382962099169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH6)) = q11EdgeS005G025082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P06AtanDown ^ 2) 5 0 q11EdgeS005G025082P06AtanH6 q11EdgeS005G025082P06AtanH5 q11EdgeS005G025082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_33533b91bc62ba68 : q11EdgeS005G025082P06AtanH4 = N3.frac (13220968508557474262875415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanH4_exact : hsum (-q11EdgeS005G025082P06AtanDown ^ 2) 4 2 = q11EdgeS005G025082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge8 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (-8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P06AtanH4 = N3.frac (13220968508557474262875415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33533b91bc62ba68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8579500800382962099169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8579500800382962099169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH5) = N3.frac (-8579500800382962099169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8579500800382962099169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220968508557474262875415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH5)) = N3.frac (13220968508557474262875415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220968508557474262875415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220968508557474262875415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH5)) = q11EdgeS005G025082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P06AtanDown ^ 2) 4 1 q11EdgeS005G025082P06AtanH5 q11EdgeS005G025082P06AtanH4 q11EdgeS005G025082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0b0deb44d2257915 : q11EdgeS005G025082P06AtanH3 = N3.frac (143894656926452341392202974311475626726957067543679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanH3_exact : hsum (-q11EdgeS005G025082P06AtanDown ^ 2) 3 3 = q11EdgeS005G025082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge8 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (-8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P06AtanH3 = N3.frac (143894656926452341392202974311475626726957067543679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b0deb44d2257915
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P06AtanH4 = N3.frac (13220968508557474262875415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33533b91bc62ba68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8579500800382962099169 : Int) * (13220968508557474262875415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-113429309901006787137403446776627459854322030135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH4) = N3.frac (-113429309901006787137403446776627459854322030135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-113429309901006787137403446776627459854322030135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143894656926452341392202974311475626726957067543679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH4)) = N3.frac (143894656926452341392202974311475626726957067543679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143894656926452341392202974311475626726957067543679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143894656926452341392202974311475626726957067543679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH4)) = q11EdgeS005G025082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P06AtanDown ^ 2) 3 2 q11EdgeS005G025082P06AtanH4 q11EdgeS005G025082P06AtanH3 q11EdgeS005G025082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dcece170eca546fc : q11EdgeS005G025082P06AtanH2 = N3.frac (1218252294270063692381164988983986143130165952379734021104125758353599991013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanH2_exact : hsum (-q11EdgeS005G025082P06AtanDown ^ 2) 2 4 = q11EdgeS005G025082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge8 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (-8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P06AtanH2 = N3.frac (1218252294270063692381164988983986143130165952379734021104125758353599991013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcece170eca546fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P06AtanH3 = N3.frac (143894656926452341392202974311475626726957067543679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b0deb44d2257915
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8579500800382962099169 : Int) * (143894656926452341392202974311475626726957067543679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1234544324271329604012035806171277667656077631013983374829467828437102751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH3) = N3.frac (-1234544324271329604012035806171277667656077631013983374829467828437102751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1234544324271329604012035806171277667656077631013983374829467828437102751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218252294270063692381164988983986143130165952379734021104125758353599991013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH3)) = N3.frac (1218252294270063692381164988983986143130165952379734021104125758353599991013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218252294270063692381164988983986143130165952379734021104125758353599991013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218252294270063692381164988983986143130165952379734021104125758353599991013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH3)) = q11EdgeS005G025082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P06AtanDown ^ 2) 2 3 q11EdgeS005G025082P06AtanH3 q11EdgeS005G025082P06AtanH2 q11EdgeS005G025082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_22eaefdea348b7b9 : q11EdgeS005G025082P06AtanH1 = N3.frac (2456613029954892753845483797795682970047690513935460922909452318175832544123318150276194732396977083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanH1_exact : hsum (-q11EdgeS005G025082P06AtanDown ^ 2) 1 5 = q11EdgeS005G025082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge8 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (-8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P06AtanH1 = N3.frac (2456613029954892753845483797795682970047690513935460922909452318175832544123318150276194732396977083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22eaefdea348b7b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P06AtanH2 = N3.frac (1218252294270063692381164988983986143130165952379734021104125758353599991013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcece170eca546fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8579500800382962099169 : Int) * (1218252294270063692381164988983986143130165952379734021104125758353599991013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10451996533758391320766272830149722318433209386473026379380738858831239153321685000326478014768197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH2) = N3.frac (-10451996533758391320766272830149722318433209386473026379380738858831239153321685000326478014768197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10451996533758391320766272830149722318433209386473026379380738858831239153321685000326478014768197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456613029954892753845483797795682970047690513935460922909452318175832544123318150276194732396977083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH2)) = N3.frac (2456613029954892753845483797795682970047690513935460922909452318175832544123318150276194732396977083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456613029954892753845483797795682970047690513935460922909452318175832544123318150276194732396977083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456613029954892753845483797795682970047690513935460922909452318175832544123318150276194732396977083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH2)) = q11EdgeS005G025082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P06AtanDown ^ 2) 1 4 q11EdgeS005G025082P06AtanH2 q11EdgeS005G025082P06AtanH1 q11EdgeS005G025082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c81615390bd6ccb8 : q11EdgeS005G025082P06AtanH0 = N3.frac (8926419314114409047129430956464466110602085822265622285710507113359567626492701965898830324454490525392376157930834398203813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanH0_exact : hsum (-q11EdgeS005G025082P06AtanDown ^ 2) 0 6 = q11EdgeS005G025082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge8 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (-8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P06AtanH0 = N3.frac (8926419314114409047129430956464466110602085822265622285710507113359567626492701965898830324454490525392376157930834398203813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c81615390bd6ccb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P06AtanH1 = N3.frac (2456613029954892753845483797795682970047690513935460922909452318175832544123318150276194732396977083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22eaefdea348b7b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8579500800382962099169 : Int) * (2456613029954892753845483797795682970047690513935460922909452318175832544123318150276194732396977083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21076513456729216028328974525970033950344749887637186247727557053776383795652773492890824661187060533028332954735666344027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH1) = N3.frac (-21076513456729216028328974525970033950344749887637186247727557053776383795652773492890824661187060533028332954735666344027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21076513456729216028328974525970033950344749887637186247727557053776383795652773492890824661187060533028332954735666344027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926419314114409047129430956464466110602085822265622285710507113359567626492701965898830324454490525392376157930834398203813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH1)) = N3.frac (8926419314114409047129430956464466110602085822265622285710507113359567626492701965898830324454490525392376157930834398203813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926419314114409047129430956464466110602085822265622285710507113359567626492701965898830324454490525392376157930834398203813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926419314114409047129430956464466110602085822265622285710507113359567626492701965898830324454490525392376157930834398203813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P06AtanDown ^ 2)) * q11EdgeS005G025082P06AtanH1)) = q11EdgeS005G025082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P06AtanDown ^ 2) 0 5 q11EdgeS005G025082P06AtanH1 q11EdgeS005G025082P06AtanH0 q11EdgeS005G025082P06AtanH1_exact hBridge33
theorem q11EdgeS005G025082P06AtanP0_exact : (q11EdgeS005G025082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G025082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0046cb40a273110 : q11EdgeS005G025082P06AtanP1 = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanP1_exact : (q11EdgeS005G025082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G025082P06AtanP1 = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0046cb40a273110
  have hBridge2 : q11EdgeS005G025082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge10 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8579500800382962099169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P06AtanP0 * (q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8579500800382962099169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8579500800382962099169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P06AtanP0 * (q11EdgeS005G025082P06AtanDown ^ 2)) = q11EdgeS005G025082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06AtanDown ^ 2) 0 q11EdgeS005G025082P06AtanP0 q11EdgeS005G025082P06AtanP1 q11EdgeS005G025082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f76bb88166976aa9 : q11EdgeS005G025082P06AtanP2 = N3.frac (73607833983771887272526889639799926990490561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanP2_exact : (q11EdgeS005G025082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G025082P06AtanP2 = N3.frac (73607833983771887272526889639799926990490561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f76bb88166976aa9
  have hBridge2 : q11EdgeS005G025082P06AtanP1 = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0046cb40a273110
  have hBridge3 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge10 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8579500800382962099169 : Int) * (8579500800382962099169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (73607833983771887272526889639799926990490561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P06AtanP1 * (q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (73607833983771887272526889639799926990490561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73607833983771887272526889639799926990490561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (73607833983771887272526889639799926990490561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P06AtanP1 * (q11EdgeS005G025082P06AtanDown ^ 2)) = q11EdgeS005G025082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06AtanDown ^ 2) 1 q11EdgeS005G025082P06AtanP1 q11EdgeS005G025082P06AtanP2 q11EdgeS005G025082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f181c19dc2b1492 : q11EdgeS005G025082P06AtanP3 = N3.frac (631518470578227104489862805516510917094311538821400005941640443809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanP3_exact : (q11EdgeS005G025082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G025082P06AtanP3 = N3.frac (631518470578227104489862805516510917094311538821400005941640443809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f181c19dc2b1492
  have hBridge2 : q11EdgeS005G025082P06AtanP2 = N3.frac (73607833983771887272526889639799926990490561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f76bb88166976aa9
  have hBridge3 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge10 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73607833983771887272526889639799926990490561 : Int) * (8579500800382962099169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (631518470578227104489862805516510917094311538821400005941640443809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P06AtanP2 * (q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (631518470578227104489862805516510917094311538821400005941640443809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (631518470578227104489862805516510917094311538821400005941640443809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (631518470578227104489862805516510917094311538821400005941640443809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P06AtanP2 * (q11EdgeS005G025082P06AtanDown ^ 2)) = q11EdgeS005G025082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06AtanDown ^ 2) 2 q11EdgeS005G025082P06AtanP2 q11EdgeS005G025082P06AtanP3 q11EdgeS005G025082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6f4ff00111d005c3 : q11EdgeS005G025082P06AtanP4 = N3.frac (5418113223782523544709095748981000391300798136866575280952210923426510244068523430094721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanP4_exact : (q11EdgeS005G025082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G025082P06AtanP4 = N3.frac (5418113223782523544709095748981000391300798136866575280952210923426510244068523430094721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f4ff00111d005c3
  have hBridge2 : q11EdgeS005G025082P06AtanP3 = N3.frac (631518470578227104489862805516510917094311538821400005941640443809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f181c19dc2b1492
  have hBridge3 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge10 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (631518470578227104489862805516510917094311538821400005941640443809 : Int) * (8579500800382962099169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5418113223782523544709095748981000391300798136866575280952210923426510244068523430094721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P06AtanP3 * (q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (5418113223782523544709095748981000391300798136866575280952210923426510244068523430094721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5418113223782523544709095748981000391300798136866575280952210923426510244068523430094721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5418113223782523544709095748981000391300798136866575280952210923426510244068523430094721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P06AtanP3 * (q11EdgeS005G025082P06AtanDown ^ 2)) = q11EdgeS005G025082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06AtanDown ^ 2) 3 q11EdgeS005G025082P06AtanP3 q11EdgeS005G025082P06AtanP4 q11EdgeS005G025082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e5da8ea40b73e3b8 : q11EdgeS005G025082P06AtanP5 = N3.frac (46484706740007671791565595816677054173443088858435456177189266216971908016601160304688967159144134582665386849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanP5_exact : (q11EdgeS005G025082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G025082P06AtanP5 = N3.frac (46484706740007671791565595816677054173443088858435456177189266216971908016601160304688967159144134582665386849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5da8ea40b73e3b8
  have hBridge2 : q11EdgeS005G025082P06AtanP4 = N3.frac (5418113223782523544709095748981000391300798136866575280952210923426510244068523430094721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f4ff00111d005c3
  have hBridge3 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge10 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5418113223782523544709095748981000391300798136866575280952210923426510244068523430094721 : Int) * (8579500800382962099169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (46484706740007671791565595816677054173443088858435456177189266216971908016601160304688967159144134582665386849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P06AtanP4 * (q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (46484706740007671791565595816677054173443088858435456177189266216971908016601160304688967159144134582665386849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46484706740007671791565595816677054173443088858435456177189266216971908016601160304688967159144134582665386849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (46484706740007671791565595816677054173443088858435456177189266216971908016601160304688967159144134582665386849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P06AtanP4 * (q11EdgeS005G025082P06AtanDown ^ 2)) = q11EdgeS005G025082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06AtanDown ^ 2) 4 q11EdgeS005G025082P06AtanP4 q11EdgeS005G025082P06AtanP5 q11EdgeS005G025082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ae9a0a7b00cac47c : q11EdgeS005G025082P06AtanP6 = N3.frac (398815578681463093014283163266119787225613169179834980542142089430637967810622405423747997143975592464185692876516363506810486428481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanP6_exact : (q11EdgeS005G025082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G025082P06AtanP6 = N3.frac (398815578681463093014283163266119787225613169179834980542142089430637967810622405423747997143975592464185692876516363506810486428481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ae9a0a7b00cac47c
  have hBridge2 : q11EdgeS005G025082P06AtanP5 = N3.frac (46484706740007671791565595816677054173443088858435456177189266216971908016601160304688967159144134582665386849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5da8ea40b73e3b8
  have hBridge3 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92625594737 : Int) * (92625594737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8579500800382962099169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P06AtanDown ^ 2) = (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanDown) := pow_two q11EdgeS005G025082P06AtanDown
  have hBridge10 : (q11EdgeS005G025082P06AtanDown ^ 2) = N3.frac (8579500800382962099169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46484706740007671791565595816677054173443088858435456177189266216971908016601160304688967159144134582665386849 : Int) * (8579500800382962099169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (398815578681463093014283163266119787225613169179834980542142089430637967810622405423747997143975592464185692876516363506810486428481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P06AtanP5 * (q11EdgeS005G025082P06AtanDown ^ 2)) = N3.frac (398815578681463093014283163266119787225613169179834980542142089430637967810622405423747997143975592464185692876516363506810486428481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (398815578681463093014283163266119787225613169179834980542142089430637967810622405423747997143975592464185692876516363506810486428481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (398815578681463093014283163266119787225613169179834980542142089430637967810622405423747997143975592464185692876516363506810486428481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P06AtanP5 * (q11EdgeS005G025082P06AtanDown ^ 2)) = q11EdgeS005G025082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P06AtanDown ^ 2) 5 q11EdgeS005G025082P06AtanP5 q11EdgeS005G025082P06AtanP6 q11EdgeS005G025082P06AtanP5_exact hBridge19
def q11EdgeS005G025082P06AtanSeries : QI := ⟨((999557878042842042311179793835547407707255369476705699412395197406325913663235565616680242705022056229924764848953596664620573125551160307878291115823487812771 : Rat) / (3465 * 2 ^ 520)), ((999557878053678593182182295899381996050740261696562269689261156027292201208700365283729276601606100684399901304754200630707277820393178195413934808648913746781 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G025082P06AtanShifted : QI := ⟨((825203430898309178572660478749897427864528338187901845240052935765759146967305358740721422390023565109209144517862825537634939649365032476409461187121536773249690056858510643 : Rat) / (330448150634765625 * 2 ^ 520)), ((825203430899342632598205195013669521606392641333717225720417282773364181239236120803756241750930212177688441300666034268579083951192249432937643935633321805466266108953385677 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G025082P06AtanPositive : QI := ⟨((956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643 : Rat) / (330448150634765625 * 2 ^ 520)), ((956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G025082P06AtanValue : QI := ⟨((-463582233269 : Rat) / 549755813888), ((-115895558317 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_34bbe1a08ff8b588 : q11EdgeS005G025082P06AtanSeries.lo = N3.frac (999557878042842042311179793835547407707255369476705699412395197406325913663235565616680242705022056229924764848953596664620573125551160307878291115823487812771) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2329c20886a771e0 : q11EdgeS005G025082P06AtanSeries.hi = N3.frac (999557878053678593182182295899381996050740261696562269689261156027292201208700365283729276601606100684399901304754200630707277820393178195413934808648913746781) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanSeries_exact : atser q11EdgeS005G025082P06AtanRatio = q11EdgeS005G025082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082P06AtanRatio q11EdgeS005G025082P06AtanDown q11EdgeS005G025082P06AtanUp q11EdgeS005G025082P06AtanH0 q11EdgeS005G025082P06AtanP6 q11EdgeS005G025082P06AtanSeries
    q11EdgeS005G025082P06AtanDown_exact q11EdgeS005G025082P06AtanUp_exact q11EdgeS005G025082P06AtanH0_exact q11EdgeS005G025082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P06AtanDown = N3.frac (92625594737) (1099511627776) := by simp only [q11EdgeS005G025082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P06AtanUp = N3.frac (46312797369) (549755813888) := by simp only [q11EdgeS005G025082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P06AtanH0 = N3.frac (8926419314114409047129430956464466110602085822265622285710507113359567626492701965898830324454490525392376157930834398203813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c81615390bd6ccb8
  have hBridge7 : q11EdgeS005G025082P06AtanP6 = N3.frac (398815578681463093014283163266119787225613169179834980542142089430637967810622405423747997143975592464185692876516363506810486428481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ae9a0a7b00cac47c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92625594737 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (92625594737 : Int) * (8926419314114409047129430956464466110602085822265622285710507113359567626492701965898830324454490525392376157930834398203813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (826814897841690756451657004958899928301699420440068941003337057984799029533057996981468251575247860004800441913962575444285663666132181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanH0) = N3.frac (826814897841690756451657004958899928301699420440068941003337057984799029533057996981468251575247860004800441913962575444285663666132181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92625594737 : Int) * (398815578681463093014283163266119787225613169179834980542142089430637967810622405423747997143975592464185692876516363506810486428481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (36940530165751337267763528033250016694056314994781613580232733725472683477791962088512192739073316668607135175093752470530804255386319640504497 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanP6) = N3.frac (36940530165751337267763528033250016694056314994781613580232733725472683477791962088512192739073316668607135175093752470530804255386319640504497) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (36940530165751337267763528033250016694056314994781613580232733725472683477791962088512192739073316668607135175093752470530804255386319640504497 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2841579243519333635981809848711539745696639614983201044633287209651744882907074006808630210697947436046702705776442497733138788875870741577269 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanP6) / (13 : Rat)) = N3.frac (2841579243519333635981809848711539745696639614983201044633287209651744882907074006808630210697947436046702705776442497733138788875870741577269) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((826814897841690756451657004958899928301699420440068941003337057984799029533057996981468251575247860004800441913962575444285663666132181 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (2841579243519333635981809848711539745696639614983201044633287209651744882907074006808630210697947436046702705776442497733138788875870741577269 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (999557878042842042311179793835547407707255369476705699412395197406325913663235565616680242705022056229924764848953596664620573125551160307878291115823487812771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanH0) - ((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanP6) / (13 : Rat))) = N3.frac (999557878042842042311179793835547407707255369476705699412395197406325913663235565616680242705022056229924764848953596664620573125551160307878291115823487812771) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((826814897841690756451657004958899928301699420440068941003337057984799029533057996981468251575247860004800441913962575444285663666132181 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (2841579243519333635981809848711539745696639614983201044633287209651744882907074006808630210697947436046702705776442497733138788875870741577269 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (999557878042861734455337382817644761649506940447143377124927030989565222343598452208718788727889240037284901624685400314371603872060450959685200900062618286941 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanH0) + ((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanP6) / (13 : Rat))) = N3.frac (999557878042861734455337382817644761649506940447143377124927030989565222343598452208718788727889240037284901624685400314371603872060450959685200900062618286941) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((46312797369 : Int) * 1099511627776 - (92625594737 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082P06AtanUp - q11EdgeS005G025082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((999557878042861734455337382817644761649506940447143377124927030989565222343598452208718788727889240037284901624685400314371603872060450959685200900062618286941 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (999557878053678593182182295899381996050740261696562269689261156027292201208700365283729276601606100684399901304754200630707277820393178195413934808648913746781 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanH0) + ((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P06AtanUp - q11EdgeS005G025082P06AtanDown)) = N3.frac (999557878053678593182182295899381996050740261696562269689261156027292201208700365283729276601606100684399901304754200630707277820393178195413934808648913746781) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G025082P06AtanSeries.lo = N3.frac (999557878042842042311179793835547407707255369476705699412395197406325913663235565616680242705022056229924764848953596664620573125551160307878291115823487812771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34bbe1a08ff8b588
  have hBridge52 : q11EdgeS005G025082P06AtanSeries.hi = N3.frac (999557878053678593182182295899381996050740261696562269689261156027292201208700365283729276601606100684399901304754200630707277820393178195413934808648913746781) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2329c20886a771e0
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (999557878042842042311179793835547407707255369476705699412395197406325913663235565616680242705022056229924764848953596664620573125551160307878291115823487812771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (999557878042842042311179793835547407707255369476705699412395197406325913663235565616680242705022056229924764848953596664620573125551160307878291115823487812771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanH0) - ((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanP6) / (13 : Rat))) = q11EdgeS005G025082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (999557878053678593182182295899381996050740261696562269689261156027292201208700365283729276601606100684399901304754200630707277820393178195413934808648913746781 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (999557878053678593182182295899381996050740261696562269689261156027292201208700365283729276601606100684399901304754200630707277820393178195413934808648913746781 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanH0) + ((q11EdgeS005G025082P06AtanDown * q11EdgeS005G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P06AtanUp - q11EdgeS005G025082P06AtanDown)) = q11EdgeS005G025082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2fd67f474f7d815b : q11EdgeS005G025082P06AtanShifted.lo = N3.frac (825203430898309178572660478749897427864528338187901845240052935765759146967305358740721422390023565109209144517862825537634939649365032476409461187121536773249690056858510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3296d9cd5e440efa : q11EdgeS005G025082P06AtanShifted.hi = N3.frac (825203430899342632598205195013669521606392641333717225720417282773364181239236120803756241750930212177688441300666034268579083951192249432937643935633321805466266108953385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanShifted_exact : atanS q11EdgeS005G025082P06AtanReduced = q11EdgeS005G025082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082P06AtanReduced q11EdgeS005G025082P06AtanRatio q11EdgeS005G025082P06AtanIndex q11EdgeS005G025082P06AtanSeries q11EdgeS005G025082P06AtanShifted
    q11EdgeS005G025082P06AtanIndex_exact q11EdgeS005G025082P06AtanRatio_exact q11EdgeS005G025082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P06AtanSeries.lo = N3.frac (999557878042842042311179793835547407707255369476705699412395197406325913663235565616680242705022056229924764848953596664620573125551160307878291115823487812771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34bbe1a08ff8b588
  have hBridge9 : q11EdgeS005G025082P06AtanSeries.hi = N3.frac (999557878053678593182182295899381996050740261696562269689261156027292201208700365283729276601606100684399901304754200630707277820393178195413934808648913746781) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2329c20886a771e0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (999557878042842042311179793835547407707255369476705699412395197406325913663235565616680242705022056229924764848953596664620573125551160307878291115823487812771 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (825203430898309178572660478749897427864528338187901845240052935765759146967305358740721422390023565109209144517862825537634939649365032476409461187121536773249690056858510643 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G025082P06AtanSeries.lo) = N3.frac (825203430898309178572660478749897427864528338187901845240052935765759146967305358740721422390023565109209144517862825537634939649365032476409461187121536773249690056858510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (999557878053678593182182295899381996050740261696562269689261156027292201208700365283729276601606100684399901304754200630707277820393178195413934808648913746781 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (825203430899342632598205195013669521606392641333717225720417282773364181239236120803756241750930212177688441300666034268579083951192249432937643935633321805466266108953385677 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G025082P06AtanSeries.hi) = N3.frac (825203430899342632598205195013669521606392641333717225720417282773364181239236120803756241750930212177688441300666034268579083951192249432937643935633321805466266108953385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082P06AtanShifted.lo = N3.frac (825203430898309178572660478749897427864528338187901845240052935765759146967305358740721422390023565109209144517862825537634939649365032476409461187121536773249690056858510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fd67f474f7d815b
  have hBridge21 : q11EdgeS005G025082P06AtanShifted.hi = N3.frac (825203430899342632598205195013669521606392641333717225720417282773364181239236120803756241750930212177688441300666034268579083951192249432937643935633321805466266108953385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3296d9cd5e440efa
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (825203430898309178572660478749897427864528338187901845240052935765759146967305358740721422390023565109209144517862825537634939649365032476409461187121536773249690056858510643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (825203430898309178572660478749897427864528338187901845240052935765759146967305358740721422390023565109209144517862825537634939649365032476409461187121536773249690056858510643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G025082P06AtanSeries.lo) = q11EdgeS005G025082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (825203430899342632598205195013669521606392641333717225720417282773364181239236120803756241750930212177688441300666034268579083951192249432937643935633321805466266108953385677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (825203430899342632598205195013669521606392641333717225720417282773364181239236120803756241750930212177688441300666034268579083951192249432937643935633321805466266108953385677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G025082P06AtanSeries.hi) = q11EdgeS005G025082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_120fea3cd02395d9 : q11EdgeS005G025082P06AtanPositive.lo = N3.frac (956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_949f29971e0d2fe2 : q11EdgeS005G025082P06AtanPositive.hi = N3.frac (956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P06AtanPositive_exact : atanP q11EdgeS005G025082P06AtanMagnitude = q11EdgeS005G025082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082P06AtanMagnitude q11EdgeS005G025082P06AtanReduced q11EdgeS005G025082P06AtanShifted q11EdgeS005G025082P06AtanPositive
    q11EdgeS005G025082P06AtanReduced_exact q11EdgeS005G025082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P06AtanMagnitude = N3.frac (34591048981593248111919) (30803548413650000000000) := by simp only [q11EdgeS005G025082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 30803548413650000000000 < (34591048981593248111919 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G025082P06AtanShifted.lo = N3.frac (825203430898309178572660478749897427864528338187901845240052935765759146967305358740721422390023565109209144517862825537634939649365032476409461187121536773249690056858510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fd67f474f7d815b
  have hBridge24 : q11EdgeS005G025082P06AtanShifted.hi = N3.frac (825203430899342632598205195013669521606392641333717225720417282773364181239236120803756241750930212177688441300666034268579083951192249432937643935633321805466266108953385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3296d9cd5e440efa
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (825203430899342632598205195013669521606392641333717225720417282773364181239236120803756241750930212177688441300666034268579083951192249432937643935633321805466266108953385677 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082P06AtanShifted.hi) = N3.frac (956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (825203430898309178572660478749897427864528338187901845240052935765759146967305358740721422390023565109209144517862825537634939649365032476409461187121536773249690056858510643 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082P06AtanShifted.lo) = N3.frac (956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G025082P06AtanPositive.lo = N3.frac (956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_120fea3cd02395d9
  have hBridge46 : q11EdgeS005G025082P06AtanPositive.hi = N3.frac (956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_949f29971e0d2fe2
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082P06AtanShifted.hi) = q11EdgeS005G025082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082P06AtanShifted.lo) = q11EdgeS005G025082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G025082P06AtanValue_exact : atanI q11EdgeS005G025082P06AtanArgument = q11EdgeS005G025082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082P06AtanArgument q11EdgeS005G025082P06AtanMagnitude q11EdgeS005G025082P06AtanPositive q11EdgeS005G025082P06AtanValue
    q11EdgeS005G025082P06AtanMagnitude_exact q11EdgeS005G025082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P06AtanArgument = N3.frac (-34591048981593248111919) (30803548413650000000000) := by simp only [q11EdgeS005G025082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-34591048981593248111919 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P06AtanPositive.lo = N3.frac (956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_120fea3cd02395d9
  have hBridge10 : q11EdgeS005G025082P06AtanPositive.hi = N3.frac (956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_949f29971e0d2fe2
  have hBridge11 : (-q11EdgeS005G025082P06AtanPositive.hi) = N3.frac (-956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597) (((330448150634765625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : (-927164466538 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (-956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 534980697012517301225000677089203330998046222792247325173585621495682428274653212938439536405237553612278383757776867852245635751024953080154808435922379201722086458526793728 rfl
  have hInt14 : (-956440644367882892969392872621774826919841267879692474744068729399981013102374570678244048466085022133024338301542041446185065027788434224083528631276128450483272365816699597 : Int) * 1099511627776 < ((-927164466538 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 599249148623495856734569552861559775245020246161674624382374837549627932179566520328613550585688236840503852292422696752448143642124335612823526373796404798277913541473206271 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082P06AtanPositive.hi)) = N3.frac (-927164466538) 1099511627776 := root129_rdn_cert (-927164466538 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082P06AtanPositive.lo) = N3.frac (-956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((-927164466536 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (-956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 537045575470329526758416401714729305171137084973905565471207499550878513756002520558656175118512300715244831753659008023090183970853164575485975287009533650537026982386860031 rfl
  have hInt19 : (-956440644366849438938177007129822667388179113584123278732489050047606369082664006319982677302907276398209776083784203762977009545710219444531876985798596974801804639673230643 : Int) * 1099511627776 ≤ (-927164466536 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 597184270165683631201153828236033801071929383980016384084752959494431846698217212708396911872413489737537404296540556581603595422296124117492359522709250349462973017613139968 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082P06AtanPositive.lo)) = N3.frac (-927164466536) 1099511627776 := root129_rup_cert (-927164466536 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P06AtanValue.lo = N3.frac (-463582233269) (549755813888) := by simp only [q11EdgeS005G025082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082P06AtanValue.hi = N3.frac (-115895558317) (137438953472) := by simp only [q11EdgeS005G025082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-927164466538 : Int) * 549755813888 = (-463582233269 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082P06AtanPositive.hi)) = q11EdgeS005G025082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-927164466536 : Int) * 137438953472 = (-115895558317 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082P06AtanPositive.lo)) = q11EdgeS005G025082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082P06 : EV := ⟨⟨((30398269195 : Rat) / 274877906944), ((121593076785 : Rat) / 1099511627776)⟩, ⟨((258169127993 : Rat) / 2199023255552), ((129084563999 : Rat) / 1099511627776)⟩, ⟨((-463582233269 : Rat) / 549755813888), ((-115895558317 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G025082P06AtU_exact : edge q11EdgeS005G025082P06U q11EdgeS005G025082Y = q11EdgeS005G025082P06 := by
  refine q11Edge082_exact q11EdgeS005G025082P06U q11EdgeS005G025082Y q11EdgeS005G025082P06LogArgument q11EdgeS005G025082P06AtanArgument q11EdgeS005G025082P06LogValue q11EdgeS005G025082P06AtanValue q11EdgeS005G025082P06
    q11EdgeS005G025082P06LogArgument_exact q11EdgeS005G025082P06AtanArgument_exact q11EdgeS005G025082P06LogValue_exact q11EdgeS005G025082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P06U = N3.frac (-34591048981593248111919) (41187662129710700845000) := by simp only [q11EdgeS005G025082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-34591048981593248111919 : Int) * 1 < (0 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082P06LogValue.lo = N3.frac (258169127993) (1099511627776) := by simp only [q11EdgeS005G025082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082P06LogValue.hi = N3.frac (129084563999) (549755813888) := by simp only [q11EdgeS005G025082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (258169127993 : Int) * (2199023255552 : Int) = (258169127993 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.lo) = N3.frac (258169127993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (129084563999 : Int) * (1099511627776 : Int) = (129084563999 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.hi) = N3.frac (129084563999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082P06AtanValue.lo = N3.frac (-463582233269) (549755813888) := by simp only [q11EdgeS005G025082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082P06AtanValue.hi = N3.frac (-115895558317) (137438953472) := by simp only [q11EdgeS005G025082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((129084563999 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-970427063777 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.hi) - (1 : Rat)) = N3.frac (-970427063777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-34591048981593248111919 : Int) * (-970427063777 : Int) * (45286313432526123538051728670720000 : Int) = (33568090096173921884577804246858063 : Int) * 41187662129710700845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.hi) - (1 : Rat))) = N3.frac (33568090096173921884577804246858063) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-463582233269 : Int) * (35379932369161034014102913024 : Int) = (-22312465259702545630815390625 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082P06AtanValue.lo) = N3.frac (-22312465259702545630815390625) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((33568090096173921884577804246858063 : Int) * 35379932369161034014102913024 + (-22312465259702545630815390625 : Int) * 45286313432526123538051728670720000) * (45286313432526123538051728670720000 : Int) = (5008134563754663477134104246858063 : Int) * 45286313432526123538051728670720000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P06AtanValue.lo)) = N3.frac (5008134563754663477134104246858063) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((258169127993 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1940854127559 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1940854127559) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-34591048981593248111919 : Int) * (-1940854127559 : Int) * (90572626865052247076103457341440000 : Int) = (67136180192520799014063574734275721 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.lo) - (1 : Rat))) = N3.frac (67136180192520799014063574734275721) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8844983092290258503525728256 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-115895558317 : Int) * (8844983092290258503525728256 : Int) = (-5578116314913603771604765625 : Int) * 8237532425942140169 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082P06AtanValue.hi) = N3.frac (-5578116314913603771604765625) (8844983092290258503525728256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8844983092290258503525728256 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((67136180192520799014063574734275721 : Int) * 8844983092290258503525728256 + (-5578116314913603771604765625 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (10016269127805496392830774734275721 : Int) * 90572626865052247076103457341440000 * 8844983092290258503525728256 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P06AtanValue.hi)) = N3.frac (10016269127805496392830774734275721) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (45286313432526123538051728670720000 : Nat) := by decide +kernel
  have hInt79 : (121593076780 : Int) * 45286313432526123538051728670720000 ≤ (5008134563754663477134104246858063 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5008134563754663477134104246858063 : Int) * 1099511627776 < ((121593076780 : Int)+1) * 45286313432526123538051728670720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P06AtanValue.lo))) = N3.frac (121593076780) 1099511627776 := root129_rdn_cert (121593076780 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt83 : ((121593076785 : Int)-1) * 90572626865052247076103457341440000 < (10016269127805496392830774734275721 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10016269127805496392830774734275721 : Int) * 1099511627776 ≤ (121593076785 : Int) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P06AtanValue.hi))) = N3.frac (121593076785) 1099511627776 := root129_rup_cert (121593076785 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082P06.g.lo = N3.frac (30398269195) (274877906944) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (121593076780 : Int) * 274877906944 = (30398269195 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P06AtanValue.lo))) = q11EdgeS005G025082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082P06.g.hi = N3.frac (121593076785) (1099511627776) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (121593076785 : Int) * 1099511627776 = (121593076785 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P06AtanValue.hi))) = q11EdgeS005G025082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082P06.l.lo = N3.frac (258169127993) (2199023255552) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (258169127993 : Int) * 2199023255552 = (258169127993 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.lo) = q11EdgeS005G025082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082P06.l.hi = N3.frac (129084563999) (1099511627776) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (129084563999 : Int) * 1099511627776 = (129084563999 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P06LogValue.hi) = q11EdgeS005G025082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082P06.a.lo = N3.frac (-463582233269) (549755813888) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-463582233269 : Int) * 549755813888 = (-463582233269 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082P06AtanValue.lo = q11EdgeS005G025082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082P06.a.hi = N3.frac (-115895558317) (137438953472) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-115895558317 : Int) * 137438953472 = (-115895558317 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082P06AtanValue.hi = q11EdgeS005G025082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082P06_exact : edge (q11EdgeS005G025082X - pinnedEdge 6) q11EdgeS005G025082Y = q11EdgeS005G025082P06 := by
  rw [q11EdgeS005G025082P06U_exact]
  exact q11EdgeS005G025082P06AtU_exact

end Li2Lean.P0.Q11Data
end
