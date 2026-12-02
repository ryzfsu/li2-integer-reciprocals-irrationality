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

def q11EdgeS005G025082F04U : Rat := ((191941092731815606535581 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082F04LogArgument : Rat := ((37790241673955517289223912457944304441019007561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082F04AtanArgument : Rat := ((191941092731815606535581 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082F04U_exact : q11EdgeS005G025082X + frequencyEdge 4 = q11EdgeS005G025082F04U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 2 + (9 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (191941092731815606535581 : Int) * 41187662129710700845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X + frequencyEdge 4) = N3.frac (191941092731815606535581) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082F04U = N3.frac (191941092731815606535581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (191941092731815606535581 : Int) * 41187662129710700845000 = (191941092731815606535581 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X + frequencyEdge 4) = q11EdgeS005G025082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082F04LogArgument_exact : q11EdgeS005G025082F04U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082F04LogArgument := by
  have hBridge1 : q11EdgeS005G025082F04U = N3.frac (191941092731815606535581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (191941092731815606535581 : Int) * (191941092731815606535581 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (36841383079083437857717589957944304441019007561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F04U * q11EdgeS005G025082F04U) = N3.frac (36841383079083437857717589957944304441019007561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04U ^ 2) = (q11EdgeS005G025082F04U * q11EdgeS005G025082F04U) := pow_two q11EdgeS005G025082F04U
  have hBridge8 : (q11EdgeS005G025082F04U ^ 2) = N3.frac (36841383079083437857717589957944304441019007561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((36841383079083437857717589957944304441019007561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (37790241673955517289223912457944304441019007561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082F04U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (37790241673955517289223912457944304441019007561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082F04LogArgument = N3.frac (37790241673955517289223912457944304441019007561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37790241673955517289223912457944304441019007561 : Int) * 1696423511711205025198814693701083714025000000 = (37790241673955517289223912457944304441019007561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082F04U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082F04AtanArgument_exact : q11EdgeS005G025082F04U / q11EdgeS005G025082Y = q11EdgeS005G025082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G025082F04U = N3.frac (191941092731815606535581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (191941092731815606535581 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (191941092731815606535581 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F04U / q11EdgeS005G025082Y) = N3.frac (191941092731815606535581) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082F04AtanArgument = N3.frac (191941092731815606535581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (191941092731815606535581 : Int) * 30803548413650000000000 = (191941092731815606535581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F04U / q11EdgeS005G025082Y) = q11EdgeS005G025082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082F04LogK : Int := 5
def q11EdgeS005G025082F04LogDown : Rat := ((47838246457 : Rat) / 68719476736)
def q11EdgeS005G025082F04LogUp : Rat := ((765411943313 : Rat) / 1099511627776)
def q11EdgeS005G025082F04LogY : Rat := ((-20881230279 : Rat) / 116557723193)
theorem q11EdgeS005G025082F04LogK_exact : logRed q11EdgeS005G025082F04LogArgument = q11EdgeS005G025082F04LogK := by
  have hBridge1 : q11EdgeS005G025082F04LogArgument = N3.frac (37790241673955517289223912457944304441019007561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (243514802714204202749177274641681511748290041 : Int) * 37790241673955517289223912457944304441019007561 + (-5424637882124557547639547968689220843808725784 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082F04LogArgument.num = (37790241673955517289223912457944304441019007561 : Int) ∧ q11EdgeS005G025082F04LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (243514802714204202749177274641681511748290041) (-5424637882124557547639547968689220843808725784) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 37790241673955517289223912457944304441019007561 := by decide +kernel
  have hInt6 : (37790241673955517289223912457944304441019007561 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 37790241673955517289223912457944304441019007561 = 154 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hInt9 : (1696423511711205025198814693701083714025000000 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1696423511711205025198814693701083714025000000 = 150 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (27142776187379280403181035099217339424400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37790241673955517289223912457944304441019007561 : Int) * 1 * (27142776187379280403181035099217339424400000000 : Int) = (37790241673955517289223912457944304441019007561 : Int) * 1696423511711205025198814693701083714025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F04LogArgument / pow2z (4 : Int)) = N3.frac (37790241673955517289223912457944304441019007561) (27142776187379280403181035099217339424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (27142776187379280403181035099217339424400000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 27142776187379280403181035099217339424400000000 < (37790241673955517289223912457944304441019007561 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G025082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (154 : Int) - 150 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37790241673955517289223912457944304441019007561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G025082F04LogArgument (4) he hBridge42
theorem q11EdgeS005G025082F04LogDown_exact : rdn (q11EdgeS005G025082F04LogArgument / pow2z q11EdgeS005G025082F04LogK) = q11EdgeS005G025082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F04LogArgument = N3.frac (37790241673955517289223912457944304441019007561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (54285552374758560806362070198434678848800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37790241673955517289223912457944304441019007561 : Int) * 1 * (54285552374758560806362070198434678848800000000 : Int) = (37790241673955517289223912457944304441019007561 : Int) * 1696423511711205025198814693701083714025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F04LogArgument / pow2z q11EdgeS005G025082F04LogK) = N3.frac (37790241673955517289223912457944304441019007561) (54285552374758560806362070198434678848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54285552374758560806362070198434678848800000000 : Nat) := by decide +kernel
  have hInt17 : (765411943312 : Int) * 54285552374758560806362070198434678848800000000 ≤ (37790241673955517289223912457944304441019007561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37790241673955517289223912457944304441019007561 : Int) * 1099511627776 < ((765411943312 : Int)+1) * 54285552374758560806362070198434678848800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082F04LogArgument / pow2z q11EdgeS005G025082F04LogK)) = N3.frac (765411943312) 1099511627776 := root129_rdn_cert (765411943312 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F04LogDown = N3.frac (47838246457) (68719476736) := by simp only [q11EdgeS005G025082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (765411943312 : Int) * 68719476736 = (47838246457 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082F04LogArgument / pow2z q11EdgeS005G025082F04LogK)) = q11EdgeS005G025082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F04LogUp_exact : rup (q11EdgeS005G025082F04LogArgument / pow2z q11EdgeS005G025082F04LogK) = q11EdgeS005G025082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F04LogArgument = N3.frac (37790241673955517289223912457944304441019007561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (54285552374758560806362070198434678848800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37790241673955517289223912457944304441019007561 : Int) * 1 * (54285552374758560806362070198434678848800000000 : Int) = (37790241673955517289223912457944304441019007561 : Int) * 1696423511711205025198814693701083714025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F04LogArgument / pow2z q11EdgeS005G025082F04LogK) = N3.frac (37790241673955517289223912457944304441019007561) (54285552374758560806362070198434678848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54285552374758560806362070198434678848800000000 : Nat) := by decide +kernel
  have hInt17 : ((765411943313 : Int)-1) * 54285552374758560806362070198434678848800000000 < (37790241673955517289223912457944304441019007561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (37790241673955517289223912457944304441019007561 : Int) * 1099511627776 ≤ (765411943313 : Int) * 54285552374758560806362070198434678848800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082F04LogArgument / pow2z q11EdgeS005G025082F04LogK)) = N3.frac (765411943313) 1099511627776 := root129_rup_cert (765411943313 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F04LogUp = N3.frac (765411943313) (1099511627776) := by simp only [q11EdgeS005G025082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (765411943313 : Int) * 1099511627776 = (765411943313 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082F04LogArgument / pow2z q11EdgeS005G025082F04LogK)) = q11EdgeS005G025082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F04LogY_exact : logCoordinate q11EdgeS005G025082F04LogDown = q11EdgeS005G025082F04LogY := by
  have hBridge1 : q11EdgeS005G025082F04LogDown = N3.frac (47838246457) (68719476736) := by simp only [q11EdgeS005G025082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((47838246457 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-20881230279 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082F04LogDown - (1 : Rat)) = N3.frac (-20881230279) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((47838246457 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (116557723193 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F04LogDown + (1 : Rat)) = N3.frac (116557723193) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-20881230279 : Int) * 68719476736 * (116557723193 : Int) = (-20881230279 : Int) * 68719476736 * (116557723193 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082F04LogDown - (1 : Rat)) / (q11EdgeS005G025082F04LogDown + (1 : Rat))) = N3.frac (-20881230279) (116557723193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082F04LogDown = ((q11EdgeS005G025082F04LogDown - (1 : Rat)) / (q11EdgeS005G025082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082F04LogDown = N3.frac (-20881230279) (116557723193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-20881230279 : Int) * 116557723193 = (-20881230279 : Int) * 116557723193 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082F04LogDown = q11EdgeS005G025082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082F04LogH0 : Rat := ((25732697237416442575526911134590409075700060308492365216043085511405385370959401616017142981363163907653615943764 : Rat) / 25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695)
def q11EdgeS005G025082F04LogH1 : Rat := ((1910590312118470886536988174898974644951433301506510637581612387766278392205396718906653527 : Rat) / 5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165)
def q11EdgeS005G025082F04LogH2 : Rat := ((28231367218333060822042118721967160021732152306499537984257063996064 : Rat) / 137914211961066025830231171703765785923302231343510430549893093078695)
def q11EdgeS005G025082F04LogH3 : Rat := ((2082296053242650687760434375432811114643063255 : Rat) / 14211991759069700578946821318821240362199564077)
def q11EdgeS005G025082F04LogH4 : Rat := ((153366963196977749028308 : Rat) / 1344984580757665001409651)
def q11EdgeS005G025082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F04LogP1 : Rat := ((436025777964626417841 : Rat) / 13585702835936010115249)
def q11EdgeS005G025082F04LogP2 : Rat := ((190118479049657696638201500910759523101281 : Rat) / 184571321546359747778530146997678446262332001)
def q11EdgeS005G025082F04LogP3 : Rat := ((82896557733078526171752607182523510740681155504103178068354321 : Rat) / 2507531126564836833276930394613923380423676933518371464543510783249)
def q11EdgeS005G025082F04LogP4 : Rat := ((36145036076155132513462452132753079178803408162480966611679281162672799508183840961 : Rat) / 34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001)
def q11EdgeS005G025082F04LogP5 : Rat := ((15760167474665029499595668604176924406753811331905679267104750761723179063828009304611016766889876985201 : Rat) / 462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249)
def q11EdgeS005G025082F04LogP6 : Rat := ((6871839283993621197949489116558311473451629754385151745422267994782808964809886708205268780972128993656454896936589199371041 : Rat) / 6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001)
theorem q11EdgeS005G025082F04LogH6_exact : hsum (q11EdgeS005G025082F04LogY ^ 2) 6 0 = q11EdgeS005G025082F04LogH6 := by
  have hBridge1 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge8 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082F04LogH5_exact : hsum (q11EdgeS005G025082F04LogY ^ 2) 5 1 = q11EdgeS005G025082F04LogH5 := by
  have hBridge1 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge8 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (436025777964626417841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13585702835936010115249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH6)) = q11EdgeS005G025082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 5 0 q11EdgeS005G025082F04LogH6 q11EdgeS005G025082F04LogH5 q11EdgeS005G025082F04LogH6_exact hBridge32
theorem q11EdgeS005G025082F04LogH4_exact : hsum (q11EdgeS005G025082F04LogY ^ 2) 4 2 = q11EdgeS005G025082F04LogH4 := by
  have hBridge1 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge8 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F04LogH4 = N3.frac (153366963196977749028308) (1344984580757665001409651) := by simp only [q11EdgeS005G025082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (149442731195296111267739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (436025777964626417841 : Int) * (1 : Int) * (149442731195296111267739 : Int) = (436025777964626417841 : Int) * 13585702835936010115249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH5) = N3.frac (436025777964626417841) (149442731195296111267739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (149442731195296111267739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1344984580757665001409651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 149442731195296111267739 + (436025777964626417841 : Int) * 9) * (1344984580757665001409651 : Int) = (153366963196977749028308 : Int) * 9 * 149442731195296111267739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH5)) = N3.frac (153366963196977749028308) (1344984580757665001409651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1344984580757665001409651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1344984580757665001409651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (153366963196977749028308 : Int) * 1344984580757665001409651 = (153366963196977749028308 : Int) * 1344984580757665001409651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH5)) = q11EdgeS005G025082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 4 1 q11EdgeS005G025082F04LogH5 q11EdgeS005G025082F04LogH4 q11EdgeS005G025082F04LogH5_exact hBridge32
theorem q11EdgeS005G025082F04LogH3_exact : hsum (q11EdgeS005G025082F04LogY ^ 2) 3 3 = q11EdgeS005G025082F04LogH3 := by
  have hBridge1 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge8 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F04LogH3 = N3.frac (2082296053242650687760434375432811114643063255) (14211991759069700578946821318821240362199564077) := by simp only [q11EdgeS005G025082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F04LogH4 = N3.frac (153366963196977749028308) (1344984580757665001409651) := by simp only [q11EdgeS005G025082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1344984580757665001409651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2030284537009957225563831616974462908885652011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (436025777964626417841 : Int) * (153366963196977749028308 : Int) * (2030284537009957225563831616974462908885652011 : Int) = (7430216604670494599514679779764029393915892 : Int) * 13585702835936010115249 * 1344984580757665001409651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH4) = N3.frac (7430216604670494599514679779764029393915892) (2030284537009957225563831616974462908885652011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2030284537009957225563831616974462908885652011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14211991759069700578946821318821240362199564077 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2030284537009957225563831616974462908885652011 + (7430216604670494599514679779764029393915892 : Int) * 7) * (14211991759069700578946821318821240362199564077 : Int) = (2082296053242650687760434375432811114643063255 : Int) * 7 * 2030284537009957225563831616974462908885652011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH4)) = N3.frac (2082296053242650687760434375432811114643063255) (14211991759069700578946821318821240362199564077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14211991759069700578946821318821240362199564077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14211991759069700578946821318821240362199564077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2082296053242650687760434375432811114643063255 : Int) * 14211991759069700578946821318821240362199564077 = (2082296053242650687760434375432811114643063255 : Int) * 14211991759069700578946821318821240362199564077 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH4)) = q11EdgeS005G025082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 3 2 q11EdgeS005G025082F04LogH4 q11EdgeS005G025082F04LogH3 q11EdgeS005G025082F04LogH4_exact hBridge32
theorem q11EdgeS005G025082F04LogH2_exact : hsum (q11EdgeS005G025082F04LogY ^ 2) 2 4 = q11EdgeS005G025082F04LogH2 := by
  have hBridge1 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge8 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F04LogH2 = N3.frac (28231367218333060822042118721967160021732152306499537984257063996064) (137914211961066025830231171703765785923302231343510430549893093078695) := by simp only [q11EdgeS005G025082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F04LogH3 = N3.frac (2082296053242650687760434375432811114643063255) (14211991759069700578946821318821240362199564077) := by simp only [q11EdgeS005G025082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14211991759069700578946821318821240362199564077 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27582842392213205166046234340753157184660446268702086109978618615739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (436025777964626417841 : Int) * (2082296053242650687760434375432811114643063255 : Int) * (27582842392213205166046234340753157184660446268702086109978618615739 : Int) = (129704965223971131199176876242800567414341207559490374855689076065 : Int) * 13585702835936010115249 * 14211991759069700578946821318821240362199564077 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH3) = N3.frac (129704965223971131199176876242800567414341207559490374855689076065) (27582842392213205166046234340753157184660446268702086109978618615739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27582842392213205166046234340753157184660446268702086109978618615739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137914211961066025830231171703765785923302231343510430549893093078695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27582842392213205166046234340753157184660446268702086109978618615739 + (129704965223971131199176876242800567414341207559490374855689076065 : Int) * 5) * (137914211961066025830231171703765785923302231343510430549893093078695 : Int) = (28231367218333060822042118721967160021732152306499537984257063996064 : Int) * 5 * 27582842392213205166046234340753157184660446268702086109978618615739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH3)) = N3.frac (28231367218333060822042118721967160021732152306499537984257063996064) (137914211961066025830231171703765785923302231343510430549893093078695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137914211961066025830231171703765785923302231343510430549893093078695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137914211961066025830231171703765785923302231343510430549893093078695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28231367218333060822042118721967160021732152306499537984257063996064 : Int) * 137914211961066025830231171703765785923302231343510430549893093078695 = (28231367218333060822042118721967160021732152306499537984257063996064 : Int) * 137914211961066025830231171703765785923302231343510430549893093078695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH3)) = q11EdgeS005G025082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 2 3 q11EdgeS005G025082F04LogH3 q11EdgeS005G025082F04LogH2 q11EdgeS005G025082F04LogH3_exact hBridge32
theorem q11EdgeS005G025082F04LogH1_exact : hsum (q11EdgeS005G025082F04LogY ^ 2) 1 5 = q11EdgeS005G025082F04LogH1 := by
  have hBridge1 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge8 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F04LogH1 = N3.frac (1910590312118470886536988174898974644951433301506510637581612387766278392205396718906653527) (5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165) := by simp only [q11EdgeS005G025082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F04LogH2 = N3.frac (28231367218333060822042118721967160021732152306499537984257063996064) (137914211961066025830231171703765785923302231343510430549893093078695) := by simp only [q11EdgeS005G025082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (137914211961066025830231171703765785923302231343510430549893093078695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1873661500555334714176107283259475707928964337894728698608251261793384584097543391176520055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (436025777964626417841 : Int) * (28231367218333060822042118721967160021732152306499537984257063996064 : Int) * (1873661500555334714176107283259475707928964337894728698608251261793384584097543391176520055 : Int) = (12309603854378724120293630546499645674156321203927312991120375324297936035951109243377824 : Int) * 13585702835936010115249 * 137914211961066025830231171703765785923302231343510430549893093078695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH2) = N3.frac (12309603854378724120293630546499645674156321203927312991120375324297936035951109243377824) (1873661500555334714176107283259475707928964337894728698608251261793384584097543391176520055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1873661500555334714176107283259475707928964337894728698608251261793384584097543391176520055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1873661500555334714176107283259475707928964337894728698608251261793384584097543391176520055 + (12309603854378724120293630546499645674156321203927312991120375324297936035951109243377824 : Int) * 3) * (5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165 : Int) = (1910590312118470886536988174898974644951433301506510637581612387766278392205396718906653527 : Int) * 3 * 1873661500555334714176107283259475707928964337894728698608251261793384584097543391176520055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH2)) = N3.frac (1910590312118470886536988174898974644951433301506510637581612387766278392205396718906653527) (5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1910590312118470886536988174898974644951433301506510637581612387766278392205396718906653527 : Int) * 5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165 = (1910590312118470886536988174898974644951433301506510637581612387766278392205396718906653527 : Int) * 5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH2)) = q11EdgeS005G025082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 1 4 q11EdgeS005G025082F04LogH2 q11EdgeS005G025082F04LogH1 q11EdgeS005G025082F04LogH2_exact hBridge32
theorem q11EdgeS005G025082F04LogH0_exact : hsum (q11EdgeS005G025082F04LogY ^ 2) 0 6 = q11EdgeS005G025082F04LogH0 := by
  have hBridge1 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge8 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F04LogH0 = N3.frac (25732697237416442575526911134590409075700060308492365216043085511405385370959401616017142981363163907653615943764) (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695) := by simp only [q11EdgeS005G025082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F04LogH1 = N3.frac (1910590312118470886536988174898974644951433301506510637581612387766278392205396718906653527) (5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165) := by simp only [q11EdgeS005G025082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (436025777964626417841 : Int) * (1910590312118470886536988174898974644951433301506510637581612387766278392205396718906653527 : Int) * (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 : Int) = (277688875737711557698242603830253257590007378792145830787049802452776193086534874987858962482395156270306125069 : Int) * 13585702835936010115249 * 5620984501666004142528321849778427123786893013684186095824753785380153752292630173529560165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH1) = N3.frac (277688875737711557698242603830253257590007378792145830787049802452776193086534874987858962482395156270306125069) (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 + (277688875737711557698242603830253257590007378792145830787049802452776193086534874987858962482395156270306125069 : Int) * 1) * (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 : Int) = (25732697237416442575526911134590409075700060308492365216043085511405385370959401616017142981363163907653615943764 : Int) * 1 * 25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH1)) = N3.frac (25732697237416442575526911134590409075700060308492365216043085511405385370959401616017142981363163907653615943764) (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25732697237416442575526911134590409075700060308492365216043085511405385370959401616017142981363163907653615943764 : Int) * 25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 = (25732697237416442575526911134590409075700060308492365216043085511405385370959401616017142981363163907653615943764 : Int) * 25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F04LogY ^ 2) * q11EdgeS005G025082F04LogH1)) = q11EdgeS005G025082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 0 5 q11EdgeS005G025082F04LogH1 q11EdgeS005G025082F04LogH0 q11EdgeS005G025082F04LogH1_exact hBridge32
theorem q11EdgeS005G025082F04LogP0_exact : (q11EdgeS005G025082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F04LogP0 := by
  have hBridge1 : q11EdgeS005G025082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082F04LogP1_exact : (q11EdgeS005G025082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F04LogP1 := by
  have hBridge1 : q11EdgeS005G025082F04LogP1 = N3.frac (436025777964626417841) (13585702835936010115249) := by simp only [q11EdgeS005G025082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge10 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (436025777964626417841 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 1 * 13585702835936010115249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F04LogP0 * (q11EdgeS005G025082F04LogY ^ 2)) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (436025777964626417841 : Int) * 13585702835936010115249 = (436025777964626417841 : Int) * 13585702835936010115249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F04LogP0 * (q11EdgeS005G025082F04LogY ^ 2)) = q11EdgeS005G025082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 0 q11EdgeS005G025082F04LogP0 q11EdgeS005G025082F04LogP1 q11EdgeS005G025082F04LogP0_exact hBridge19
theorem q11EdgeS005G025082F04LogP2_exact : (q11EdgeS005G025082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F04LogP2 := by
  have hBridge1 : q11EdgeS005G025082F04LogP2 = N3.frac (190118479049657696638201500910759523101281) (184571321546359747778530146997678446262332001) := by simp only [q11EdgeS005G025082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F04LogP1 = N3.frac (436025777964626417841) (13585702835936010115249) := by simp only [q11EdgeS005G025082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge10 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge9.trans hBridge8
  have hInt11 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (184571321546359747778530146997678446262332001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (436025777964626417841 : Int) * (436025777964626417841 : Int) * (184571321546359747778530146997678446262332001 : Int) = (190118479049657696638201500910759523101281 : Int) * 13585702835936010115249 * 13585702835936010115249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F04LogP1 * (q11EdgeS005G025082F04LogY ^ 2)) = N3.frac (190118479049657696638201500910759523101281) (184571321546359747778530146997678446262332001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184571321546359747778530146997678446262332001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (184571321546359747778530146997678446262332001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (190118479049657696638201500910759523101281 : Int) * 184571321546359747778530146997678446262332001 = (190118479049657696638201500910759523101281 : Int) * 184571321546359747778530146997678446262332001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F04LogP1 * (q11EdgeS005G025082F04LogY ^ 2)) = q11EdgeS005G025082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 1 q11EdgeS005G025082F04LogP1 q11EdgeS005G025082F04LogP2 q11EdgeS005G025082F04LogP1_exact hBridge19
theorem q11EdgeS005G025082F04LogP3_exact : (q11EdgeS005G025082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F04LogP3 := by
  have hBridge1 : q11EdgeS005G025082F04LogP3 = N3.frac (82896557733078526171752607182523510740681155504103178068354321) (2507531126564836833276930394613923380423676933518371464543510783249) := by simp only [q11EdgeS005G025082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F04LogP2 = N3.frac (190118479049657696638201500910759523101281) (184571321546359747778530146997678446262332001) := by simp only [q11EdgeS005G025082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge10 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge9.trans hBridge8
  have hInt11 : (184571321546359747778530146997678446262332001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2507531126564836833276930394613923380423676933518371464543510783249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (190118479049657696638201500910759523101281 : Int) * (436025777964626417841 : Int) * (2507531126564836833276930394613923380423676933518371464543510783249 : Int) = (82896557733078526171752607182523510740681155504103178068354321 : Int) * 184571321546359747778530146997678446262332001 * 13585702835936010115249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F04LogP2 * (q11EdgeS005G025082F04LogY ^ 2)) = N3.frac (82896557733078526171752607182523510740681155504103178068354321) (2507531126564836833276930394613923380423676933518371464543510783249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2507531126564836833276930394613923380423676933518371464543510783249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2507531126564836833276930394613923380423676933518371464543510783249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82896557733078526171752607182523510740681155504103178068354321 : Int) * 2507531126564836833276930394613923380423676933518371464543510783249 = (82896557733078526171752607182523510740681155504103178068354321 : Int) * 2507531126564836833276930394613923380423676933518371464543510783249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F04LogP2 * (q11EdgeS005G025082F04LogY ^ 2)) = q11EdgeS005G025082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 2 q11EdgeS005G025082F04LogP2 q11EdgeS005G025082F04LogP3 q11EdgeS005G025082F04LogP2_exact hBridge19
theorem q11EdgeS005G025082F04LogP4_exact : (q11EdgeS005G025082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F04LogP4 := by
  have hBridge1 : q11EdgeS005G025082F04LogP4 = N3.frac (36145036076155132513462452132753079178803408162480966611679281162672799508183840961) (34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001) := by simp only [q11EdgeS005G025082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F04LogP3 = N3.frac (82896557733078526171752607182523510740681155504103178068354321) (2507531126564836833276930394613923380423676933518371464543510783249) := by simp only [q11EdgeS005G025082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge10 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge9.trans hBridge8
  have hInt11 : (2507531126564836833276930394613923380423676933518371464543510783249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82896557733078526171752607182523510740681155504103178068354321 : Int) * (436025777964626417841 : Int) * (34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001 : Int) = (36145036076155132513462452132753079178803408162480966611679281162672799508183840961 : Int) * 2507531126564836833276930394613923380423676933518371464543510783249 * 13585702835936010115249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F04LogP3 * (q11EdgeS005G025082F04LogY ^ 2)) = N3.frac (36145036076155132513462452132753079178803408162480966611679281162672799508183840961) (34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36145036076155132513462452132753079178803408162480966611679281162672799508183840961 : Int) * 34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001 = (36145036076155132513462452132753079178803408162480966611679281162672799508183840961 : Int) * 34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F04LogP3 * (q11EdgeS005G025082F04LogY ^ 2)) = q11EdgeS005G025082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 3 q11EdgeS005G025082F04LogP3 q11EdgeS005G025082F04LogP4 q11EdgeS005G025082F04LogP3_exact hBridge19
theorem q11EdgeS005G025082F04LogP5_exact : (q11EdgeS005G025082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F04LogP5 := by
  have hBridge1 : q11EdgeS005G025082F04LogP5 = N3.frac (15760167474665029499595668604176924406753811331905679267104750761723179063828009304611016766889876985201) (462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249) := by simp only [q11EdgeS005G025082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F04LogP4 = N3.frac (36145036076155132513462452132753079178803408162480966611679281162672799508183840961) (34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001) := by simp only [q11EdgeS005G025082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge10 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge9.trans hBridge8
  have hInt11 : (34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36145036076155132513462452132753079178803408162480966611679281162672799508183840961 : Int) * (436025777964626417841 : Int) * (462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249 : Int) = (15760167474665029499595668604176924406753811331905679267104750761723179063828009304611016766889876985201 : Int) * 34066572737369722075929223331990467416890260688995067247422750214425174256318970748664001 * 13585702835936010115249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F04LogP4 * (q11EdgeS005G025082F04LogY ^ 2)) = N3.frac (15760167474665029499595668604176924406753811331905679267104750761723179063828009304611016766889876985201) (462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15760167474665029499595668604176924406753811331905679267104750761723179063828009304611016766889876985201 : Int) * 462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249 = (15760167474665029499595668604176924406753811331905679267104750761723179063828009304611016766889876985201 : Int) * 462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F04LogP4 * (q11EdgeS005G025082F04LogY ^ 2)) = q11EdgeS005G025082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 4 q11EdgeS005G025082F04LogP4 q11EdgeS005G025082F04LogP5 q11EdgeS005G025082F04LogP4_exact hBridge19
theorem q11EdgeS005G025082F04LogP6_exact : (q11EdgeS005G025082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F04LogP6 := by
  have hBridge1 : q11EdgeS005G025082F04LogP6 = N3.frac (6871839283993621197949489116558311473451629754385151745422267994782808964809886708205268780972128993656454896936589199371041) (6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001) := by simp only [q11EdgeS005G025082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F04LogP5 = N3.frac (15760167474665029499595668604176924406753811331905679267104750761723179063828009304611016766889876985201) (462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249) := by simp only [q11EdgeS005G025082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge10 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge9.trans hBridge8
  have hInt11 : (462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15760167474665029499595668604176924406753811331905679267104750761723179063828009304611016766889876985201 : Int) * (436025777964626417841 : Int) * (6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001 : Int) = (6871839283993621197949489116558311473451629754385151745422267994782808964809886708205268780972128993656454896936589199371041 : Int) * 462818333848704200324157609650184651238364598721822170641018831071865621415870304382350618525104886388787451249 * 13585702835936010115249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F04LogP5 * (q11EdgeS005G025082F04LogY ^ 2)) = N3.frac (6871839283993621197949489116558311473451629754385151745422267994782808964809886708205268780972128993656454896936589199371041) (6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6871839283993621197949489116558311473451629754385151745422267994782808964809886708205268780972128993656454896936589199371041 : Int) * 6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001 = (6871839283993621197949489116558311473451629754385151745422267994782808964809886708205268780972128993656454896936589199371041 : Int) * 6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F04LogP5 * (q11EdgeS005G025082F04LogY ^ 2)) = q11EdgeS005G025082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04LogY ^ 2) 5 q11EdgeS005G025082F04LogP5 q11EdgeS005G025082F04LogP6 q11EdgeS005G025082F04LogP5_exact hBridge19
def q11EdgeS005G025082F04LogPositive : QI := ⟨((3412365886033 : Rat) / 1099511627776), ((3412365886925 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082F04LogPositive_exact : logPos q11EdgeS005G025082F04LogArgument q11EdgeS005G025082F04LogK = q11EdgeS005G025082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082F04LogArgument q11EdgeS005G025082F04LogK q11EdgeS005G025082F04LogDown q11EdgeS005G025082F04LogUp q11EdgeS005G025082F04LogY q11EdgeS005G025082F04LogH0 q11EdgeS005G025082F04LogP6 q11EdgeS005G025082F04LogPositive
    q11EdgeS005G025082F04LogDown_exact q11EdgeS005G025082F04LogUp_exact q11EdgeS005G025082F04LogY_exact q11EdgeS005G025082F04LogH0_exact q11EdgeS005G025082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F04LogDown = N3.frac (47838246457) (68719476736) := by simp only [q11EdgeS005G025082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F04LogUp = N3.frac (765411943313) (1099511627776) := by simp only [q11EdgeS005G025082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F04LogY = N3.frac (-20881230279) (116557723193) := by simp only [q11EdgeS005G025082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082F04LogH0 = N3.frac (25732697237416442575526911134590409075700060308492365216043085511405385370959401616017142981363163907653615943764) (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695) := by simp only [q11EdgeS005G025082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F04LogP6 = N3.frac (6871839283993621197949489116558311473451629754385151745422267994782808964809886708205268780972128993656454896936589199371041) (6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001) := by simp only [q11EdgeS005G025082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (47838246457 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (116557723193 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-20881230279 : Int) * 1 < (0 : Int) * 116557723193 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082F04LogY) = N3.frac (20881230279) (116557723193) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-20881230279) (116557723193))
  have hInt18 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-20881230279 : Int) * (25732697237416442575526911134590409075700060308492365216043085511405385370959401616017142981363163907653615943764 : Int) * (2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 : Int) = (-537330376714279872440557281162951494254504502435816857389565253749344332851741104304098697405512830883736645088761998030156 : Int) * 116557723193 * 25455008361678731017828668530760155818110052929700219385256035708952609177872866741029284018880768751383309818695 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0) = N3.frac (-537330376714279872440557281162951494254504502435816857389565253749344332851741104304098697405512830883736645088761998030156) (2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-537330376714279872440557281162951494254504502435816857389565253749344332851741104304098697405512830883736645088761998030156 : Int) * (2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 : Int) = (-1074660753428559744881114562325902988509009004871633714779130507498688665703482208608197394811025661767473290177523996060312 : Int) * 1 * 2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) = N3.frac (-1074660753428559744881114562325902988509009004871633714779130507498688665703482208608197394811025661767473290177523996060312) (2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (732881435689109502018479315928012679181786811471746266339121348890477086775699806854069924434606750577593992858126798654969185757800444251951193 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20881230279 : Int) * (6871839283993621197949489116558311473451629754385151745422267994782808964809886708205268780972128993656454896936589199371041 : Int) * (732881435689109502018479315928012679181786811471746266339121348890477086775699806854069924434606750577593992858126798654969185757800444251951193 : Int) = (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439 : Int) * 116557723193 * 6287712350691519757425391732686062121970045879598449358663437708614414241886982110742523488223081685891712447754545584579941458996001 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) = N3.frac (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439) (732881435689109502018479315928012679181786811471746266339121348890477086775699806854069924434606750577593992858126798654969185757800444251951193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (116557723193 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-20881230279 : Int) * (-20881230279 : Int) * (13585702835936010115249 : Int) = (436025777964626417841 : Int) * 116557723193 * 116557723193 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) = N3.frac (436025777964626417841) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082F04LogY ^ 2) = (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogY) := pow_two q11EdgeS005G025082F04LogY
  have hBridge39 : (q11EdgeS005G025082F04LogY ^ 2) = N3.frac (436025777964626417841) (13585702835936010115249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 13585702835936010115249 - (436025777964626417841 : Int) * 1) * (13585702835936010115249 : Int) = (13149677057971383697408 : Int) * 1 * 13585702835936010115249 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2)) = N3.frac (13149677057971383697408) (13585702835936010115249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (732881435689109502018479315928012679181786811471746266339121348890477086775699806854069924434606750577593992858126798654969185757800444251951193 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (13585702835936010115249 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (709360002752499859480774875675534579099211270362515405006455343914291027107958259064933520513559809897560465233347010030215541934697586156896256 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (13149677057971383697408 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439 : Int) * 13585702835936010115249 * (709360002752499859480774875675534579099211270362515405006455343914291027107958259064933520513559809897560465233347010030215541934697586156896256 : Int) = (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439 : Int) * 732881435689109502018479315928012679181786811471746266339121348890477086775699806854069924434606750577593992858126798654969185757800444251951193 * (13149677057971383697408 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))) = N3.frac (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439) (709360002752499859480774875675534579099211270362515405006455343914291027107958259064933520513559809897560465233347010030215541934697586156896256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (709360002752499859480774875675534579099211270362515405006455343914291027107958259064933520513559809897560465233347010030215541934697586156896256 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (354680001376249929740387437837767289549605635181257702503227671957145513553979129532466760256779904948780232616673505015107770967348793078448128 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439 : Int) * (354680001376249929740387437837767289549605635181257702503227671957145513553979129532466760256779904948780232616673505015107770967348793078448128 : Int) = (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439 : Int) * 1 * 709360002752499859480774875675534579099211270362515405006455343914291027107958259064933520513559809897560465233347010030215541934697586156896256 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2)))) = N3.frac (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439) (354680001376249929740387437837767289549605635181257702503227671957145513553979129532466760256779904948780232616673505015107770967348793078448128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G025082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G025082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G025082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((765411943313 : Int) * 68719476736 - (47838246457 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082F04LogUp - q11EdgeS005G025082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (765411943312 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (47838246457 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (765411943312 : Int) = (1 : Int) * 1099511627776 * (47838246457 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F04LogUp - q11EdgeS005G025082F04LogDown) / q11EdgeS005G025082F04LogDown) = N3.frac (1) (765411943312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (354680001376249929740387437837767289549605635181257702503227671957145513553979129532466760256779904948780232616673505015107770967348793078448128 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1074660753428559744881114562325902988509009004871633714779130507498688665703482208608197394811025661767473290177523996060312 : Int) * 354680001376249929740387437837767289549605635181257702503227671957145513553979129532466760256779904948780232616673505015107770967348793078448128 - (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439 : Int) * 2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135) * (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 : Int) = (-7065720935122972270085043930367536541803619386688880769608545250570611260861362466829052756472598164996991571598887558985941811635748747635309793 : Int) * 2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 * 354680001376249929740387437837767289549605635181257702503227671957145513553979129532466760256779904948780232616673505015107770967348793078448128 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))))) = N3.frac (-7065720935122972270085043930367536541803619386688880769608545250570611260861362466829052756472598164996991571598887558985941811635748747635309793) (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7065720935122972270085043930367536541803619386688880769608545250570611260861362466829052756472598164996991571598887558985941811635748747635309793 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040) * (372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 : Int) = (1154742734479655208101239945438562618745683214377721274172696697723421514129021945450687788680954675277203574814170329200706252720911627241927154905068414143843 : Int) * 19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))))) + ((q11EdgeS005G025082F04LogK : Rat) * L2.lo)) = N3.frac (1154742734479655208101239945438562618745683214377721274172696697723421514129021945450687788680954675277203574814170329200706252720911627241927154905068414143843) (372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (354680001376249929740387437837767289549605635181257702503227671957145513553979129532466760256779904948780232616673505015107770967348793078448128 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1074660753428559744881114562325902988509009004871633714779130507498688665703482208608197394811025661767473290177523996060312 : Int) * 354680001376249929740387437837767289549605635181257702503227671957145513553979129532466760256779904948780232616673505015107770967348793078448128 + (143492458529349283001479124853258373808551275869164563654521162093511404584660851809935496216568638997432964917710130732890949084950439 : Int) * 2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135) * (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 : Int) = (-7065720919338801831856622800204832807945198267748240424000443248573283430575107962516359057379693581174441281881261418037827431017744348290761503 : Int) * 2966977818496049958771577094508092247720820005790576859578045635596621732509616902146267302579683229794780061687610826493135 * 354680001376249929740387437837767289549605635181257702503227671957145513553979129532466760256779904948780232616673505015107770967348793078448128 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))))) = N3.frac (-7065720919338801831856622800204832807945198267748240424000443248573283430575107962516359057379693581174441281881261418037827431017744348290761503) (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (765411943312 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7065720919338801831856622800204832807945198267748240424000443248573283430575107962516359057379693581174441281881261418037827431017744348290761503 : Int) * 765411943312 + (1 : Int) * 19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040) * (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 : Int) = (-7065720919313315686459826883248620664034688352925616319074097132099559249846141914937935728179279480628333530069244951724905128881417257903735583 : Int) * 19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 * 765411943312 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))))) + ((q11EdgeS005G025082F04LogUp - q11EdgeS005G025082F04LogDown) / q11EdgeS005G025082F04LogDown)) = N3.frac (-7065720919313315686459826883248620664034688352925616319074097132099559249846141914937935728179279480628333530069244951724905128881417257903735583) (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7065720919313315686459826883248620664034688352925616319074097132099559249846141914937935728179279480628333530069244951724905128881417257903735583 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040) * (372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 : Int) = (1154742734781200476803227289178975990946602128775316688432809263110115428145814398485648192972501743777533286739681824430846008861123051184697709390695033827997 : Int) * 19507400075693746135721309081077200925228309934969173637677521957643003245468852124285671814122894772182912793917042775830927403204183619314647040 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))))) + ((q11EdgeS005G025082F04LogUp - q11EdgeS005G025082F04LogDown) / q11EdgeS005G025082F04LogDown)) + ((q11EdgeS005G025082F04LogK : Rat) * L2.hi)) = N3.frac (1154742734781200476803227289178975990946602128775316688432809263110115428145814398485648192972501743777533286739681824430846008861123051184697709390695033827997) (372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3412365886033 : Int) * 372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 ≤ (1154742734479655208101239945438562618745683214377721274172696697723421514129021945450687788680954675277203574814170329200706252720911627241927154905068414143843 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1154742734479655208101239945438562618745683214377721274172696697723421514129021945450687788680954675277203574814170329200706252720911627241927154905068414143843 : Int) * 1099511627776 < ((3412365886033 : Int)+1) * 372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))))) + ((q11EdgeS005G025082F04LogK : Rat) * L2.lo))) = N3.frac (3412365886033) 1099511627776 := root129_rdn_cert (3412365886033 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3412365886925 : Int)-1) * 372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 < (1154742734781200476803227289178975990946602128775316688432809263110115428145814398485648192972501743777533286739681824430846008861123051184697709390695033827997 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1154742734781200476803227289178975990946602128775316688432809263110115428145814398485648192972501743777533286739681824430846008861123051184697709390695033827997 : Int) * 1099511627776 ≤ (3412365886925 : Int) * 372074128641009257044244939443153398994985769938834641221571387436733307752015154348100124628503699725778823736515861050241993011554405580800000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))))) + ((q11EdgeS005G025082F04LogUp - q11EdgeS005G025082F04LogDown) / q11EdgeS005G025082F04LogDown)) + ((q11EdgeS005G025082F04LogK : Rat) * L2.hi))) = N3.frac (3412365886925) 1099511627776 := root129_rup_cert (3412365886925 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082F04LogPositive.lo = N3.frac (3412365886033) (1099511627776) := by simp only [q11EdgeS005G025082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082F04LogPositive.hi = N3.frac (3412365886925) (1099511627776) := by simp only [q11EdgeS005G025082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3412365886033 : Int) * 1099511627776 = (3412365886033 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))))) + ((q11EdgeS005G025082F04LogK : Rat) * L2.lo))) = q11EdgeS005G025082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3412365886925 : Int) * 1099511627776 = (3412365886925 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082F04LogY * q11EdgeS005G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F04LogY) * q11EdgeS005G025082F04LogP6) / ((1 : Rat) - (q11EdgeS005G025082F04LogY ^ 2))))) + ((q11EdgeS005G025082F04LogUp - q11EdgeS005G025082F04LogDown) / q11EdgeS005G025082F04LogDown)) + ((q11EdgeS005G025082F04LogK : Rat) * L2.hi))) = q11EdgeS005G025082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082F04LogValue : QI := ⟨((3412365886033 : Rat) / 1099511627776), ((3412365886925 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082F04LogValue_exact : logI q11EdgeS005G025082F04LogArgument = q11EdgeS005G025082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082F04LogArgument q11EdgeS005G025082F04LogK q11EdgeS005G025082F04LogPositive q11EdgeS005G025082F04LogValue q11EdgeS005G025082F04LogK_exact q11EdgeS005G025082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F04LogArgument = N3.frac (37790241673955517289223912457944304441019007561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (37790241673955517289223912457944304441019007561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F04LogPositive.lo = N3.frac (3412365886033) (1099511627776) := by simp only [q11EdgeS005G025082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082F04LogPositive.hi = N3.frac (3412365886925) (1099511627776) := by simp only [q11EdgeS005G025082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082F04LogValue.lo = N3.frac (3412365886033) (1099511627776) := by simp only [q11EdgeS005G025082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082F04LogValue.hi = N3.frac (3412365886925) (1099511627776) := by simp only [q11EdgeS005G025082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3412365886033 : Int) * 1099511627776 = (3412365886033 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F04LogPositive.lo = q11EdgeS005G025082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3412365886925 : Int) * 1099511627776 = (3412365886925 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082F04LogPositive.hi = q11EdgeS005G025082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082F04AtanMagnitude : Rat := ((191941092731815606535581 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082F04AtanReduced : Rat := ((30803548413650000000000 : Rat) / 191941092731815606535581)
def q11EdgeS005G025082F04AtanRatio : Rat := ((-68726899077215606535581 : Rat) / 798567919340912426142324)
def q11EdgeS005G025082F04AtanDown : Rat := ((-47313461289 : Rat) / 549755813888)
def q11EdgeS005G025082F04AtanUp : Rat := ((-94626922577 : Rat) / 1099511627776)
def q11EdgeS005G025082F04AtanIndex : Nat := 1
theorem q11EdgeS005G025082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082F04AtanArgument = q11EdgeS005G025082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082F04AtanArgument = N3.frac (191941092731815606535581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 30803548413650000000000 ≤ (191941092731815606535581 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G025082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082F04AtanMagnitude = N3.frac (191941092731815606535581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (191941092731815606535581 : Int) * 30803548413650000000000 = (191941092731815606535581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082F04AtanArgument = q11EdgeS005G025082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082F04AtanMagnitude = q11EdgeS005G025082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G025082F04AtanMagnitude = N3.frac (191941092731815606535581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 30803548413650000000000 < (191941092731815606535581 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 30803548413650000000000 * (191941092731815606535581 : Int) = (30803548413650000000000 : Int) * 1 * (191941092731815606535581 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G025082F04AtanMagnitude) = N3.frac (30803548413650000000000) (191941092731815606535581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G025082F04AtanReduced = N3.frac (30803548413650000000000) (191941092731815606535581) := by simp only [q11EdgeS005G025082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (30803548413650000000000 : Int) * 191941092731815606535581 = (30803548413650000000000 : Int) * 191941092731815606535581 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G025082F04AtanMagnitude) = q11EdgeS005G025082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G025082F04AtanIndex_exact : atIdx q11EdgeS005G025082F04AtanReduced = q11EdgeS005G025082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G025082F04AtanReduced = N3.frac (30803548413650000000000) (191941092731815606535581) := by simp only [q11EdgeS005G025082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (191941092731815606535581 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 191941092731815606535581 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (191941092731815606535581 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (30803548413650000000000 : Int) * 8 < (3 : Int) * 191941092731815606535581 := by decide +kernel
  have hBridge25 : q11EdgeS005G025082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G025082F04AtanIndex]
theorem q11EdgeS005G025082F04AtanRatio_exact : (q11EdgeS005G025082F04AtanReduced - (q11EdgeS005G025082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082F04AtanReduced * ((q11EdgeS005G025082F04AtanIndex : Rat) / 4)) = q11EdgeS005G025082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G025082F04AtanReduced = N3.frac (30803548413650000000000) (191941092731815606535581) := by simp only [q11EdgeS005G025082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G025082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G025082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G025082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (767764370927262426142324 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((30803548413650000000000 : Int) * 4 - (1 : Int) * 191941092731815606535581) * (767764370927262426142324 : Int) = (-68726899077215606535581 : Int) * 191941092731815606535581 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082F04AtanReduced - ((q11EdgeS005G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-68726899077215606535581) (767764370927262426142324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30803548413650000000000 : Int) * (1 : Int) * (191941092731815606535581 : Int) = (7700887103412500000000 : Int) * 191941092731815606535581 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F04AtanReduced * ((q11EdgeS005G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (7700887103412500000000) (191941092731815606535581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 191941092731815606535581 + (7700887103412500000000 : Int) * 1) * (191941092731815606535581 : Int) = (199641979835228106535581 : Int) * 1 * 191941092731815606535581 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082F04AtanReduced * ((q11EdgeS005G025082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (199641979835228106535581) (191941092731815606535581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (767764370927262426142324 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (191941092731815606535581 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (798567919340912426142324 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (199641979835228106535581 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-68726899077215606535581 : Int) * 191941092731815606535581 * (798567919340912426142324 : Int) = (-68726899077215606535581 : Int) * 767764370927262426142324 * (199641979835228106535581 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082F04AtanReduced - ((q11EdgeS005G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F04AtanReduced * ((q11EdgeS005G025082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-68726899077215606535581) (798567919340912426142324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082F04AtanRatio = N3.frac (-68726899077215606535581) (798567919340912426142324) := by simp only [q11EdgeS005G025082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (798567919340912426142324 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (798567919340912426142324 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-68726899077215606535581 : Int) * 798567919340912426142324 = (-68726899077215606535581 : Int) * 798567919340912426142324 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082F04AtanReduced - ((q11EdgeS005G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F04AtanReduced * ((q11EdgeS005G025082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082F04AtanDown_exact : rdn q11EdgeS005G025082F04AtanRatio = q11EdgeS005G025082F04AtanDown := by
  have hBridge1 : q11EdgeS005G025082F04AtanRatio = N3.frac (-68726899077215606535581) (798567919340912426142324) := by simp only [q11EdgeS005G025082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (798567919340912426142324 : Nat) := by decide +kernel
  have hInt3 : (-94626922578 : Int) * 798567919340912426142324 ≤ (-68726899077215606535581 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-68726899077215606535581 : Int) * 1099511627776 < ((-94626922578 : Int)+1) * 798567919340912426142324 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082F04AtanRatio) = N3.frac (-94626922578) 1099511627776 := root129_rdn_cert (-94626922578 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-94626922578 : Int) * 549755813888 = (-47313461289 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082F04AtanRatio) = q11EdgeS005G025082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082F04AtanUp_exact : rup q11EdgeS005G025082F04AtanRatio = q11EdgeS005G025082F04AtanUp := by
  have hBridge1 : q11EdgeS005G025082F04AtanRatio = N3.frac (-68726899077215606535581) (798567919340912426142324) := by simp only [q11EdgeS005G025082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (798567919340912426142324 : Nat) := by decide +kernel
  have hInt3 : ((-94626922577 : Int)-1) * 798567919340912426142324 < (-68726899077215606535581 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-68726899077215606535581 : Int) * 1099511627776 ≤ (-94626922577 : Int) * 798567919340912426142324 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082F04AtanRatio) = N3.frac (-94626922577) 1099511627776 := root129_rup_cert (-94626922577 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F04AtanUp = N3.frac (-94626922577) (1099511627776) := by simp only [q11EdgeS005G025082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-94626922577 : Int) * 1099511627776 = (-94626922577 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082F04AtanRatio) = q11EdgeS005G025082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082F04AtanH0 : Rat := ((968479031670121701472615102904463074217772131684702900108426433109865806156873217262852780854952582152984804524780070253 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G025082F04AtanH1 : Rat := ((3198123549353022619057398418038556587785699804425773234168675969090506817901663225166881542953641 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G025082F04AtanH2 : Rat := ((2114555924158180375744336592015857669235354333673735369678190771442968013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G025082F04AtanH3 : Rat := ((999029070040959189547332619527726199082184430311 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G025082F04AtanH4 : Rat := ((3304398931367918916568295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G025082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F04AtanP1 : Rat := ((2238563619145701541521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G025082F04AtanP2 : Rat := ((5011167076962701501183485988199595686993441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G025082F04AtanP3 : Rat := ((11217816307949411368438786432122892929762013621246866363516163761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G025082F04AtanP4 : Rat := ((25111795473234905910419714218327214319884371153086037823406780981075799672777977020481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G025082F04AtanP5 : Rat := ((56214351757811375922764040757217871311827538226384382327816706529349892193600052763738323113002996288891601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G025082F04AtanP6 : Rat := ((125839402718895762911748989085637882948754447433299338988119769716444748885828727875967704415058943418532871872047367514169665121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G025082F04AtanH6_exact : hsum (-q11EdgeS005G025082F04AtanDown ^ 2) 6 0 = q11EdgeS005G025082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge8 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (-2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082F04AtanH5_exact : hsum (-q11EdgeS005G025082F04AtanDown ^ 2) 5 1 = q11EdgeS005G025082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge8 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (-2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2238563619145701541521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH6)) = q11EdgeS005G025082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F04AtanDown ^ 2) 5 0 q11EdgeS005G025082F04AtanH6 q11EdgeS005G025082F04AtanH5 q11EdgeS005G025082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e95282c770e90d0 : q11EdgeS005G025082F04AtanH4 = N3.frac (3304398931367918916568295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanH4_exact : hsum (-q11EdgeS005G025082F04AtanDown ^ 2) 4 2 = q11EdgeS005G025082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge8 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (-2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F04AtanH4 = N3.frac (3304398931367918916568295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e95282c770e90d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2238563619145701541521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2238563619145701541521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH5) = N3.frac (-2238563619145701541521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2238563619145701541521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304398931367918916568295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH5)) = N3.frac (3304398931367918916568295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304398931367918916568295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304398931367918916568295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH5)) = q11EdgeS005G025082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F04AtanDown ^ 2) 4 1 q11EdgeS005G025082F04AtanH5 q11EdgeS005G025082F04AtanH4 q11EdgeS005G025082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eac7cf57d7ac6434 : q11EdgeS005G025082F04AtanH3 = N3.frac (999029070040959189547332619527726199082184430311) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanH3_exact : hsum (-q11EdgeS005G025082F04AtanDown ^ 2) 3 3 = q11EdgeS005G025082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge8 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (-2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F04AtanH3 = N3.frac (999029070040959189547332619527726199082184430311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eac7cf57d7ac6434
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F04AtanH4 = N3.frac (3304398931367918916568295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e95282c770e90d0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2238563619145701541521 : Int) * (3304398931367918916568295 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-821900803433795245385814709245482418752741855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH4) = N3.frac (-821900803433795245385814709245482418752741855) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-821900803433795245385814709245482418752741855 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999029070040959189547332619527726199082184430311 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH4)) = N3.frac (999029070040959189547332619527726199082184430311) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999029070040959189547332619527726199082184430311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999029070040959189547332619527726199082184430311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH4)) = q11EdgeS005G025082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F04AtanDown ^ 2) 3 2 q11EdgeS005G025082F04AtanH4 q11EdgeS005G025082F04AtanH3 q11EdgeS005G025082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8508b8d12c729d2a : q11EdgeS005G025082F04AtanH2 = N3.frac (2114555924158180375744336592015857669235354333673735369678190771442968013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanH2_exact : hsum (-q11EdgeS005G025082F04AtanDown ^ 2) 2 4 = q11EdgeS005G025082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge8 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (-2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F04AtanH2 = N3.frac (2114555924158180375744336592015857669235354333673735369678190771442968013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8508b8d12c729d2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F04AtanH3 = N3.frac (999029070040959189547332619527726199082184430311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eac7cf57d7ac6434
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2238563619145701541521 : Int) * (999029070040959189547332619527726199082184430311 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2236390130662654157113642713093234023917445950948737862373337897443031 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH3) = N3.frac (-2236390130662654157113642713093234023917445950948737862373337897443031) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2236390130662654157113642713093234023917445950948737862373337897443031 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2114555924158180375744336592015857669235354333673735369678190771442968013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH3)) = N3.frac (2114555924158180375744336592015857669235354333673735369678190771442968013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2114555924158180375744336592015857669235354333673735369678190771442968013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2114555924158180375744336592015857669235354333673735369678190771442968013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH3)) = q11EdgeS005G025082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F04AtanDown ^ 2) 2 3 q11EdgeS005G025082F04AtanH3 q11EdgeS005G025082F04AtanH2 q11EdgeS005G025082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93f72c214a1f62e3 : q11EdgeS005G025082F04AtanH1 = N3.frac (3198123549353022619057398418038556587785699804425773234168675969090506817901663225166881542953641) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanH1_exact : hsum (-q11EdgeS005G025082F04AtanDown ^ 2) 1 5 = q11EdgeS005G025082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge8 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (-2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F04AtanH1 = N3.frac (3198123549353022619057398418038556587785699804425773234168675969090506817901663225166881542953641) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93f72c214a1f62e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F04AtanH2 = N3.frac (2114555924158180375744336592015857669235354333673735369678190771442968013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8508b8d12c729d2a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2238563619145701541521 : Int) * (2114555924158180375744336592015857669235354333673735369678190771442968013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-4733567962469519848163231585165465688674597883220531878164024641126105524376075672029594367773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH2) = N3.frac (-4733567962469519848163231585165465688674597883220531878164024641126105524376075672029594367773) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-4733567962469519848163231585165465688674597883220531878164024641126105524376075672029594367773 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3198123549353022619057398418038556587785699804425773234168675969090506817901663225166881542953641 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH2)) = N3.frac (3198123549353022619057398418038556587785699804425773234168675969090506817901663225166881542953641) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3198123549353022619057398418038556587785699804425773234168675969090506817901663225166881542953641 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3198123549353022619057398418038556587785699804425773234168675969090506817901663225166881542953641 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH2)) = q11EdgeS005G025082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F04AtanDown ^ 2) 1 4 q11EdgeS005G025082F04AtanH2 q11EdgeS005G025082F04AtanH1 q11EdgeS005G025082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf61c85718068b6f : q11EdgeS005G025082F04AtanH0 = N3.frac (968479031670121701472615102904463074217772131684702900108426433109865806156873217262852780854952582152984804524780070253) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanH0_exact : hsum (-q11EdgeS005G025082F04AtanDown ^ 2) 0 6 = q11EdgeS005G025082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge8 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (-2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F04AtanH0 = N3.frac (968479031670121701472615102904463074217772131684702900108426433109865806156873217262852780854952582152984804524780070253) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bf61c85718068b6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F04AtanH1 = N3.frac (3198123549353022619057398418038556587785699804425773234168675969090506817901663225166881542953641) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93f72c214a1f62e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2238563619145701541521 : Int) * (3198123549353022619057398418038556587785699804425773234168675969090506817901663225166881542953641 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2386401009038266317940445163075569939392643939565705789819516370748778292818052202394739665411739236490509156379875987 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH1) = N3.frac (-2386401009038266317940445163075569939392643939565705789819516370748778292818052202394739665411739236490509156379875987) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2386401009038266317940445163075569939392643939565705789819516370748778292818052202394739665411739236490509156379875987 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968479031670121701472615102904463074217772131684702900108426433109865806156873217262852780854952582152984804524780070253 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH1)) = N3.frac (968479031670121701472615102904463074217772131684702900108426433109865806156873217262852780854952582152984804524780070253) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968479031670121701472615102904463074217772131684702900108426433109865806156873217262852780854952582152984804524780070253 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968479031670121701472615102904463074217772131684702900108426433109865806156873217262852780854952582152984804524780070253 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F04AtanDown ^ 2)) * q11EdgeS005G025082F04AtanH1)) = q11EdgeS005G025082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F04AtanDown ^ 2) 0 5 q11EdgeS005G025082F04AtanH1 q11EdgeS005G025082F04AtanH0 q11EdgeS005G025082F04AtanH1_exact hBridge33
theorem q11EdgeS005G025082F04AtanP0_exact : (q11EdgeS005G025082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G025082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b524bc50102de3d9 : q11EdgeS005G025082F04AtanP1 = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanP1_exact : (q11EdgeS005G025082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G025082F04AtanP1 = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b524bc50102de3d9
  have hBridge2 : q11EdgeS005G025082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge10 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2238563619145701541521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F04AtanP0 * (q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2238563619145701541521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2238563619145701541521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F04AtanP0 * (q11EdgeS005G025082F04AtanDown ^ 2)) = q11EdgeS005G025082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04AtanDown ^ 2) 0 q11EdgeS005G025082F04AtanP0 q11EdgeS005G025082F04AtanP1 q11EdgeS005G025082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2496eacd3dc617ed : q11EdgeS005G025082F04AtanP2 = N3.frac (5011167076962701501183485988199595686993441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanP2_exact : (q11EdgeS005G025082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G025082F04AtanP2 = N3.frac (5011167076962701501183485988199595686993441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2496eacd3dc617ed
  have hBridge2 : q11EdgeS005G025082F04AtanP1 = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b524bc50102de3d9
  have hBridge3 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge10 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2238563619145701541521 : Int) * (2238563619145701541521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5011167076962701501183485988199595686993441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F04AtanP1 * (q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (5011167076962701501183485988199595686993441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5011167076962701501183485988199595686993441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5011167076962701501183485988199595686993441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F04AtanP1 * (q11EdgeS005G025082F04AtanDown ^ 2)) = q11EdgeS005G025082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04AtanDown ^ 2) 1 q11EdgeS005G025082F04AtanP1 q11EdgeS005G025082F04AtanP2 q11EdgeS005G025082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d1362735b515d6a : q11EdgeS005G025082F04AtanP3 = N3.frac (11217816307949411368438786432122892929762013621246866363516163761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanP3_exact : (q11EdgeS005G025082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G025082F04AtanP3 = N3.frac (11217816307949411368438786432122892929762013621246866363516163761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d1362735b515d6a
  have hBridge2 : q11EdgeS005G025082F04AtanP2 = N3.frac (5011167076962701501183485988199595686993441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2496eacd3dc617ed
  have hBridge3 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge10 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5011167076962701501183485988199595686993441 : Int) * (2238563619145701541521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11217816307949411368438786432122892929762013621246866363516163761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F04AtanP2 * (q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (11217816307949411368438786432122892929762013621246866363516163761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11217816307949411368438786432122892929762013621246866363516163761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11217816307949411368438786432122892929762013621246866363516163761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F04AtanP2 * (q11EdgeS005G025082F04AtanDown ^ 2)) = q11EdgeS005G025082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04AtanDown ^ 2) 2 q11EdgeS005G025082F04AtanP2 q11EdgeS005G025082F04AtanP3 q11EdgeS005G025082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b15f5b520f789d5 : q11EdgeS005G025082F04AtanP4 = N3.frac (25111795473234905910419714218327214319884371153086037823406780981075799672777977020481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanP4_exact : (q11EdgeS005G025082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G025082F04AtanP4 = N3.frac (25111795473234905910419714218327214319884371153086037823406780981075799672777977020481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b15f5b520f789d5
  have hBridge2 : q11EdgeS005G025082F04AtanP3 = N3.frac (11217816307949411368438786432122892929762013621246866363516163761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d1362735b515d6a
  have hBridge3 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge10 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11217816307949411368438786432122892929762013621246866363516163761 : Int) * (2238563619145701541521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (25111795473234905910419714218327214319884371153086037823406780981075799672777977020481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F04AtanP3 * (q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (25111795473234905910419714218327214319884371153086037823406780981075799672777977020481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25111795473234905910419714218327214319884371153086037823406780981075799672777977020481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (25111795473234905910419714218327214319884371153086037823406780981075799672777977020481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F04AtanP3 * (q11EdgeS005G025082F04AtanDown ^ 2)) = q11EdgeS005G025082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04AtanDown ^ 2) 3 q11EdgeS005G025082F04AtanP3 q11EdgeS005G025082F04AtanP4 q11EdgeS005G025082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3dd03a61ad899bc : q11EdgeS005G025082F04AtanP5 = N3.frac (56214351757811375922764040757217871311827538226384382327816706529349892193600052763738323113002996288891601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanP5_exact : (q11EdgeS005G025082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G025082F04AtanP5 = N3.frac (56214351757811375922764040757217871311827538226384382327816706529349892193600052763738323113002996288891601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3dd03a61ad899bc
  have hBridge2 : q11EdgeS005G025082F04AtanP4 = N3.frac (25111795473234905910419714218327214319884371153086037823406780981075799672777977020481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b15f5b520f789d5
  have hBridge3 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge10 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25111795473234905910419714218327214319884371153086037823406780981075799672777977020481 : Int) * (2238563619145701541521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (56214351757811375922764040757217871311827538226384382327816706529349892193600052763738323113002996288891601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F04AtanP4 * (q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (56214351757811375922764040757217871311827538226384382327816706529349892193600052763738323113002996288891601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56214351757811375922764040757217871311827538226384382327816706529349892193600052763738323113002996288891601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (56214351757811375922764040757217871311827538226384382327816706529349892193600052763738323113002996288891601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F04AtanP4 * (q11EdgeS005G025082F04AtanDown ^ 2)) = q11EdgeS005G025082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04AtanDown ^ 2) 4 q11EdgeS005G025082F04AtanP4 q11EdgeS005G025082F04AtanP5 q11EdgeS005G025082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a4213be2957cd9f4 : q11EdgeS005G025082F04AtanP6 = N3.frac (125839402718895762911748989085637882948754447433299338988119769716444748885828727875967704415058943418532871872047367514169665121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanP6_exact : (q11EdgeS005G025082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G025082F04AtanP6 = N3.frac (125839402718895762911748989085637882948754447433299338988119769716444748885828727875967704415058943418532871872047367514169665121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a4213be2957cd9f4
  have hBridge2 : q11EdgeS005G025082F04AtanP5 = N3.frac (56214351757811375922764040757217871311827538226384382327816706529349892193600052763738323113002996288891601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3dd03a61ad899bc
  have hBridge3 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47313461289 : Int) * (-47313461289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2238563619145701541521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F04AtanDown ^ 2) = (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanDown) := pow_two q11EdgeS005G025082F04AtanDown
  have hBridge10 : (q11EdgeS005G025082F04AtanDown ^ 2) = N3.frac (2238563619145701541521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56214351757811375922764040757217871311827538226384382327816706529349892193600052763738323113002996288891601 : Int) * (2238563619145701541521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (125839402718895762911748989085637882948754447433299338988119769716444748885828727875967704415058943418532871872047367514169665121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F04AtanP5 * (q11EdgeS005G025082F04AtanDown ^ 2)) = N3.frac (125839402718895762911748989085637882948754447433299338988119769716444748885828727875967704415058943418532871872047367514169665121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125839402718895762911748989085637882948754447433299338988119769716444748885828727875967704415058943418532871872047367514169665121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (125839402718895762911748989085637882948754447433299338988119769716444748885828727875967704415058943418532871872047367514169665121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F04AtanP5 * (q11EdgeS005G025082F04AtanDown ^ 2)) = q11EdgeS005G025082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F04AtanDown ^ 2) 5 q11EdgeS005G025082F04AtanP5 q11EdgeS005G025082F04AtanP6 q11EdgeS005G025082F04AtanP5_exact hBridge19
def q11EdgeS005G025082F04AtanSeries : QI := ⟨((-180035420385757273565793396664220472437781917994828395775457284992755681156221206348163653358350780488204061244585360851817945956425925821753287216844788489 : Rat) / (5005 * 2 ^ 507)), ((-180035420383845419595034441517190631023985878534845658946114622238618159135083732753263735443158722350807272608925225724677737091769635653304424291625577719 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G025082F04AtanShifted : QI := ⟨((31824183442181317076527784955734211014461210388590350295947839628481688608345516397101431754515271108498459399273579386653313814775142939442956164546473135114502241555783 : Rat) / (477313995361328125 * 2 ^ 507)), ((31824183442363645679790980476623017364120800075435557803185731958164189454693957059391445280082272408459322983749618281842074281855759922497265323986163038985215358757561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G025082F04AtanPositive : QI := ⟨((282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159 : Rat) / (477313995361328125 * 2 ^ 507)), ((282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G025082F04AtanValue : QI := ⟨((388036566443 : Rat) / 274877906944), ((776073132887 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_56d7d6b10565b8fe : q11EdgeS005G025082F04AtanSeries.lo = N3.frac (-180035420385757273565793396664220472437781917994828395775457284992755681156221206348163653358350780488204061244585360851817945956425925821753287216844788489) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85f46f436392c577 : q11EdgeS005G025082F04AtanSeries.hi = N3.frac (-180035420383845419595034441517190631023985878534845658946114622238618159135083732753263735443158722350807272608925225724677737091769635653304424291625577719) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanSeries_exact : atser q11EdgeS005G025082F04AtanRatio = q11EdgeS005G025082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082F04AtanRatio q11EdgeS005G025082F04AtanDown q11EdgeS005G025082F04AtanUp q11EdgeS005G025082F04AtanH0 q11EdgeS005G025082F04AtanP6 q11EdgeS005G025082F04AtanSeries
    q11EdgeS005G025082F04AtanDown_exact q11EdgeS005G025082F04AtanUp_exact q11EdgeS005G025082F04AtanH0_exact q11EdgeS005G025082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F04AtanDown = N3.frac (-47313461289) (549755813888) := by simp only [q11EdgeS005G025082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F04AtanUp = N3.frac (-94626922577) (1099511627776) := by simp only [q11EdgeS005G025082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F04AtanH0 = N3.frac (968479031670121701472615102904463074217772131684702900108426433109865806156873217262852780854952582152984804524780070253) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bf61c85718068b6f
  have hBridge7 : q11EdgeS005G025082F04AtanP6 = N3.frac (125839402718895762911748989085637882948754447433299338988119769716444748885828727875967704415058943418532871872047367514169665121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a4213be2957cd9f4
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-47313461289 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-47313461289 : Int) * (968479031670121701472615102904463074217772131684702900108426433109865806156873217262852780854952582152984804524780070253 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-45822095174132508140543388964867065127332495708287201017746067945647983703587998826246871584686799319625838824688413895154015936117 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanH0) = N3.frac (-45822095174132508140543388964867065127332495708287201017746067945647983703587998826246871584686799319625838824688413895154015936117) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G025082F04AtanDown) = N3.frac (47313461289) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-47313461289) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (47313461289 : Int) * (125839402718895762911748989085637882948754447433299338988119769716444748885828727875967704415058943418532871872047367514169665121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5953897709171356027351157718388211480767806719401993684763693155374603133116983397043713176256085708085996358492110084056022609680527000969 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G025082F04AtanDown) * q11EdgeS005G025082F04AtanP6) = N3.frac (5953897709171356027351157718388211480767806719401993684763693155374603133116983397043713176256085708085996358492110084056022609680527000969) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5953897709171356027351157718388211480767806719401993684763693155374603133116983397043713176256085708085996358492110084056022609680527000969 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5953897709171356027351157718388211480767806719401993684763693155374603133116983397043713176256085708085996358492110084056022609680527000969 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G025082F04AtanDown) * q11EdgeS005G025082F04AtanP6) / (13 : Rat)) = N3.frac (5953897709171356027351157718388211480767806719401993684763693155374603133116983397043713176256085708085996358492110084056022609680527000969) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-45822095174132508140543388964867065127332495708287201017746067945647983703587998826246871584686799319625838824688413895154015936117 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5953897709171356027351157718388211480767806719401993684763693155374603133116983397043713176256085708085996358492110084056022609680527000969 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-180035420385757273565793396664220472437781917994828395775457284992755681156221206348163653358350780488204061244585360851817945956425925821753287216844788489 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanH0) - (((-q11EdgeS005G025082F04AtanDown) * q11EdgeS005G025082F04AtanP6) / (13 : Rat))) = N3.frac (-180035420385757273565793396664220472437781917994828395775457284992755681156221206348163653358350780488204061244585360851817945956425925821753287216844788489) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-45822095174132508140543388964867065127332495708287201017746067945647983703587998826246871584686799319625838824688413895154015936117 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5953897709171356027351157718388211480767806719401993684763693155374603133116983397043713176256085708085996358492110084056022609680527000969 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-180035420385752689064557334720079412046338759071988204564283345457618413112491567903751153281135056829058344058590134634621907031661202684343833211054042359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanH0) + (((-q11EdgeS005G025082F04AtanDown) * q11EdgeS005G025082F04AtanP6) / (13 : Rat))) = N3.frac (-180035420385752689064557334720079412046338759071988204564283345457618413112491567903751153281135056829058344058590134634621907031661202684343833211054042359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-94626922577 : Int) * 549755813888 - (-47313461289 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G025082F04AtanUp - q11EdgeS005G025082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-180035420385752689064557334720079412046338759071988204564283345457618413112491567903751153281135056829058344058590134634621907031661202684343833211054042359 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-180035420383845419595034441517190631023985878534845658946114622238618159135083732753263735443158722350807272608925225724677737091769635653304424291625577719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanH0) + (((-q11EdgeS005G025082F04AtanDown) * q11EdgeS005G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F04AtanUp - q11EdgeS005G025082F04AtanDown)) = N3.frac (-180035420383845419595034441517190631023985878534845658946114622238618159135083732753263735443158722350807272608925225724677737091769635653304424291625577719) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G025082F04AtanSeries.lo = N3.frac (-180035420385757273565793396664220472437781917994828395775457284992755681156221206348163653358350780488204061244585360851817945956425925821753287216844788489) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56d7d6b10565b8fe
  have hBridge53 : q11EdgeS005G025082F04AtanSeries.hi = N3.frac (-180035420383845419595034441517190631023985878534845658946114622238618159135083732753263735443158722350807272608925225724677737091769635653304424291625577719) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85f46f436392c577
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-180035420385757273565793396664220472437781917994828395775457284992755681156221206348163653358350780488204061244585360851817945956425925821753287216844788489 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-180035420385757273565793396664220472437781917994828395775457284992755681156221206348163653358350780488204061244585360851817945956425925821753287216844788489 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanH0) - (((-q11EdgeS005G025082F04AtanDown) * q11EdgeS005G025082F04AtanP6) / (13 : Rat))) = q11EdgeS005G025082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-180035420383845419595034441517190631023985878534845658946114622238618159135083732753263735443158722350807272608925225724677737091769635653304424291625577719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-180035420383845419595034441517190631023985878534845658946114622238618159135083732753263735443158722350807272608925225724677737091769635653304424291625577719 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G025082F04AtanDown * q11EdgeS005G025082F04AtanH0) + (((-q11EdgeS005G025082F04AtanDown) * q11EdgeS005G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F04AtanUp - q11EdgeS005G025082F04AtanDown)) = q11EdgeS005G025082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f5592c202bdae537 : q11EdgeS005G025082F04AtanShifted.lo = N3.frac (31824183442181317076527784955734211014461210388590350295947839628481688608345516397101431754515271108498459399273579386653313814775142939442956164546473135114502241555783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d95534d607914907 : q11EdgeS005G025082F04AtanShifted.hi = N3.frac (31824183442363645679790980476623017364120800075435557803185731958164189454693957059391445280082272408459322983749618281842074281855759922497265323986163038985215358757561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanShifted_exact : atanS q11EdgeS005G025082F04AtanReduced = q11EdgeS005G025082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082F04AtanReduced q11EdgeS005G025082F04AtanRatio q11EdgeS005G025082F04AtanIndex q11EdgeS005G025082F04AtanSeries q11EdgeS005G025082F04AtanShifted
    q11EdgeS005G025082F04AtanIndex_exact q11EdgeS005G025082F04AtanRatio_exact q11EdgeS005G025082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F04AtanSeries.lo = N3.frac (-180035420385757273565793396664220472437781917994828395775457284992755681156221206348163653358350780488204061244585360851817945956425925821753287216844788489) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56d7d6b10565b8fe
  have hBridge9 : q11EdgeS005G025082F04AtanSeries.hi = N3.frac (-180035420383845419595034441517190631023985878534845658946114622238618159135083732753263735443158722350807272608925225724677737091769635653304424291625577719) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85f46f436392c577
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-180035420385757273565793396664220472437781917994828395775457284992755681156221206348163653358350780488204061244585360851817945956425925821753287216844788489 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (31824183442181317076527784955734211014461210388590350295947839628481688608345516397101431754515271108498459399273579386653313814775142939442956164546473135114502241555783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G025082F04AtanSeries.lo) = N3.frac (31824183442181317076527784955734211014461210388590350295947839628481688608345516397101431754515271108498459399273579386653313814775142939442956164546473135114502241555783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-180035420383845419595034441517190631023985878534845658946114622238618159135083732753263735443158722350807272608925225724677737091769635653304424291625577719 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (31824183442363645679790980476623017364120800075435557803185731958164189454693957059391445280082272408459322983749618281842074281855759922497265323986163038985215358757561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G025082F04AtanSeries.hi) = N3.frac (31824183442363645679790980476623017364120800075435557803185731958164189454693957059391445280082272408459322983749618281842074281855759922497265323986163038985215358757561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082F04AtanShifted.lo = N3.frac (31824183442181317076527784955734211014461210388590350295947839628481688608345516397101431754515271108498459399273579386653313814775142939442956164546473135114502241555783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5592c202bdae537
  have hBridge21 : q11EdgeS005G025082F04AtanShifted.hi = N3.frac (31824183442363645679790980476623017364120800075435557803185731958164189454693957059391445280082272408459322983749618281842074281855759922497265323986163038985215358757561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d95534d607914907
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (31824183442181317076527784955734211014461210388590350295947839628481688608345516397101431754515271108498459399273579386653313814775142939442956164546473135114502241555783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (31824183442181317076527784955734211014461210388590350295947839628481688608345516397101431754515271108498459399273579386653313814775142939442956164546473135114502241555783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G025082F04AtanSeries.lo) = q11EdgeS005G025082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (31824183442363645679790980476623017364120800075435557803185731958164189454693957059391445280082272408459322983749618281842074281855759922497265323986163038985215358757561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (31824183442363645679790980476623017364120800075435557803185731958164189454693957059391445280082272408459322983749618281842074281855759922497265323986163038985215358757561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G025082F04AtanSeries.hi) = q11EdgeS005G025082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ddb50d8d1b134b92 : q11EdgeS005G025082F04AtanPositive.lo = N3.frac (282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca628aca9d360619 : q11EdgeS005G025082F04AtanPositive.hi = N3.frac (282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F04AtanPositive_exact : atanP q11EdgeS005G025082F04AtanMagnitude = q11EdgeS005G025082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082F04AtanMagnitude q11EdgeS005G025082F04AtanReduced q11EdgeS005G025082F04AtanShifted q11EdgeS005G025082F04AtanPositive
    q11EdgeS005G025082F04AtanReduced_exact q11EdgeS005G025082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F04AtanMagnitude = N3.frac (191941092731815606535581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 30803548413650000000000 < (191941092731815606535581 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G025082F04AtanShifted.lo = N3.frac (31824183442181317076527784955734211014461210388590350295947839628481688608345516397101431754515271108498459399273579386653313814775142939442956164546473135114502241555783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5592c202bdae537
  have hBridge24 : q11EdgeS005G025082F04AtanShifted.hi = N3.frac (31824183442363645679790980476623017364120800075435557803185731958164189454693957059391445280082272408459322983749618281842074281855759922497265323986163038985215358757561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d95534d607914907
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (31824183442363645679790980476623017364120800075435557803185731958164189454693957059391445280082272408459322983749618281842074281855759922497265323986163038985215358757561 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082F04AtanShifted.hi) = N3.frac (282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (31824183442181317076527784955734211014461210388590350295947839628481688608345516397101431754515271108498459399273579386653313814775142939442956164546473135114502241555783 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082F04AtanShifted.lo) = N3.frac (282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G025082F04AtanPositive.lo = N3.frac (282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddb50d8d1b134b92
  have hBridge46 : q11EdgeS005G025082F04AtanPositive.hi = N3.frac (282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca628aca9d360619
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082F04AtanShifted.hi) = q11EdgeS005G025082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082F04AtanShifted.lo) = q11EdgeS005G025082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G025082F04AtanValue_exact : atanI q11EdgeS005G025082F04AtanArgument = q11EdgeS005G025082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082F04AtanArgument q11EdgeS005G025082F04AtanMagnitude q11EdgeS005G025082F04AtanPositive q11EdgeS005G025082F04AtanValue
    q11EdgeS005G025082F04AtanMagnitude_exact q11EdgeS005G025082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F04AtanArgument = N3.frac (191941092731815606535581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 30803548413650000000000 ≤ (191941092731815606535581 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G025082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F04AtanPositive.lo = N3.frac (282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddb50d8d1b134b92
  have hBridge10 : q11EdgeS005G025082F04AtanPositive.hi = N3.frac (282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca628aca9d360619
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1552146265772 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92349864969318156437034772199917309932836574979084751834521811706182337736410942610381627134216149799368001773814869764185325134115578760490813630525572440225656428560384 rfl
  have hInt13 : (282322042936495090892108008074068693477478494818389400935526593436158417345771288879852884522704828170515785875813276336352223887899720972238842694386978021988701195769159 : Int) * 1099511627776 < ((1552146265772 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107641834158125569874195872729552096278641616432603959974119219755257477339338522077005663052443399841015150741546924124988653979802345949371360204738427559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS005G025082F04AtanPositive.lo) = N3.frac (1552146265772) 1099511627776 := root129_rdn_cert (1552146265772 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1552146265774 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92830586305381035896126259033809215773670521672899094773463921444431448557658345461193122926582917069255020501299529047038161899856783755343019773844171359772639003410431 rfl
  have hInt17 : (282322042936677419496371162090594718458694237729881955473821876722899361751162934699450097123650576793913585911222612979742900117557146924739021749396257549408725182147257 : Int) * 1099511627776 ≤ (1552146265774 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107161112822062690415104385895660190437807669738789617035177110017008366518091119226194167260076632571128132014062264842135817214061140954519154061419828640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS005G025082F04AtanPositive.hi) = N3.frac (1552146265774) 1099511627776 := root129_rup_cert (1552146265774 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G025082F04AtanValue.lo = N3.frac (388036566443) (274877906944) := by simp only [q11EdgeS005G025082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G025082F04AtanValue.hi = N3.frac (776073132887) (549755813888) := by simp only [q11EdgeS005G025082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1552146265772 : Int) * 274877906944 = (388036566443 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G025082F04AtanPositive.lo) = q11EdgeS005G025082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1552146265774 : Int) * 549755813888 = (776073132887 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G025082F04AtanPositive.hi) = q11EdgeS005G025082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G025082F04 : EV := ⟨⟨((3988009013519 : Rat) / 1099511627776), ((249250563475 : Rat) / 68719476736)⟩, ⟨((3412365886033 : Rat) / 2199023255552), ((3412365886925 : Rat) / 2199023255552)⟩, ⟨((388036566443 : Rat) / 274877906944), ((776073132887 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G025082F04AtU_exact : edge q11EdgeS005G025082F04U q11EdgeS005G025082Y = q11EdgeS005G025082F04 := by
  refine q11Edge082_exact q11EdgeS005G025082F04U q11EdgeS005G025082Y q11EdgeS005G025082F04LogArgument q11EdgeS005G025082F04AtanArgument q11EdgeS005G025082F04LogValue q11EdgeS005G025082F04AtanValue q11EdgeS005G025082F04
    q11EdgeS005G025082F04LogArgument_exact q11EdgeS005G025082F04AtanArgument_exact q11EdgeS005G025082F04LogValue_exact q11EdgeS005G025082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F04U = N3.frac (191941092731815606535581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 41187662129710700845000 ≤ (191941092731815606535581 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G025082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082F04LogValue.lo = N3.frac (3412365886033) (1099511627776) := by simp only [q11EdgeS005G025082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082F04LogValue.hi = N3.frac (3412365886925) (1099511627776) := by simp only [q11EdgeS005G025082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3412365886033 : Int) * (2199023255552 : Int) = (3412365886033 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.lo) = N3.frac (3412365886033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3412365886925 : Int) * (2199023255552 : Int) = (3412365886925 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.hi) = N3.frac (3412365886925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082F04AtanValue.lo = N3.frac (388036566443) (274877906944) := by simp only [q11EdgeS005G025082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082F04AtanValue.hi = N3.frac (776073132887) (549755813888) := by simp only [q11EdgeS005G025082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3412365886033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1213342630481 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.lo) - (1 : Rat)) = N3.frac (1213342630481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (191941092731815606535581 : Int) * (1213342630481 : Int) * (90572626865052247076103457341440000 : Int) = (232890310352618698312930345861644461 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.lo) - (1 : Rat))) = N3.frac (232890310352618698312930345861644461) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (388036566443 : Int) * (17689966184580517007051456512 : Int) = (18676411188583539801792109375 : Int) * 8237532425942140169 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082F04AtanValue.lo) = N3.frac (18676411188583539801792109375) (17689966184580517007051456512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((232890310352618698312930345861644461 : Int) * 17689966184580517007051456512 + (18676411188583539801792109375 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (328513535638166422098105945861644461 : Int) * 90572626865052247076103457341440000 * 17689966184580517007051456512 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F04AtanValue.lo)) = N3.frac (328513535638166422098105945861644461) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3412365886925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1213342631373 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.hi) - (1 : Rat)) = N3.frac (1213342631373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (191941092731815606535581 : Int) * (1213342631373 : Int) * (90572626865052247076103457341440000 : Int) = (232890310523830153029709866891382713 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.hi) - (1 : Rat))) = N3.frac (232890310523830153029709866891382713) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (776073132887 : Int) * (35379932369161034014102913024 : Int) = (37352822377215210147980546875 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082F04AtanValue.hi) = N3.frac (37352822377215210147980546875) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((232890310523830153029709866891382713 : Int) * 35379932369161034014102913024 + (37352822377215210147980546875 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (328513535809501091008540066891382713 : Int) * 90572626865052247076103457341440000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F04AtanValue.hi)) = N3.frac (328513535809501091008540066891382713) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt79 : (3988009013519 : Int) * 90572626865052247076103457341440000 ≤ (328513535638166422098105945861644461 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (328513535638166422098105945861644461 : Int) * 1099511627776 < ((3988009013519 : Int)+1) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F04AtanValue.lo))) = N3.frac (3988009013519) 1099511627776 := root129_rdn_cert (3988009013519 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt83 : ((3988009015600 : Int)-1) * 90572626865052247076103457341440000 < (328513535809501091008540066891382713 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (328513535809501091008540066891382713 : Int) * 1099511627776 ≤ (3988009015600 : Int) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F04AtanValue.hi))) = N3.frac (3988009015600) 1099511627776 := root129_rup_cert (3988009015600 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082F04.g.lo = N3.frac (3988009013519) (1099511627776) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3988009013519 : Int) * 1099511627776 = (3988009013519 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F04AtanValue.lo))) = q11EdgeS005G025082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082F04.g.hi = N3.frac (249250563475) (68719476736) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3988009015600 : Int) * 68719476736 = (249250563475 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F04AtanValue.hi))) = q11EdgeS005G025082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082F04.l.lo = N3.frac (3412365886033) (2199023255552) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3412365886033 : Int) * 2199023255552 = (3412365886033 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.lo) = q11EdgeS005G025082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082F04.l.hi = N3.frac (3412365886925) (2199023255552) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3412365886925 : Int) * 2199023255552 = (3412365886925 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F04LogValue.hi) = q11EdgeS005G025082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082F04.a.lo = N3.frac (388036566443) (274877906944) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (388036566443 : Int) * 274877906944 = (388036566443 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082F04AtanValue.lo = q11EdgeS005G025082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082F04.a.hi = N3.frac (776073132887) (549755813888) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (776073132887 : Int) * 549755813888 = (776073132887 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082F04AtanValue.hi = q11EdgeS005G025082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082F04_exact : edge (q11EdgeS005G025082X + frequencyEdge 4) q11EdgeS005G025082Y = q11EdgeS005G025082F04 := by
  rw [q11EdgeS005G025082F04U_exact]
  exact q11EdgeS005G025082F04AtU_exact

end Li2Lean.P0.Q11Data
end
