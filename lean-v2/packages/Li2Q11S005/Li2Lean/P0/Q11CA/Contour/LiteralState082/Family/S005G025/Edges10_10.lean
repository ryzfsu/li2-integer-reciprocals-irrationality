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

def q11EdgeS005G025082F01U : Rat := ((68378106342683504000581 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082F01LogArgument : Rat := ((5624424021883413470944609773288214231648337561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082F01AtanArgument : Rat := ((68378106342683504000581 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082F01U_exact : q11EdgeS005G025082X + frequencyEdge 1 = q11EdgeS005G025082F01U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 2 + (3 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (68378106342683504000581 : Int) * 41187662129710700845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X + frequencyEdge 1) = N3.frac (68378106342683504000581) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082F01U = N3.frac (68378106342683504000581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68378106342683504000581 : Int) * 41187662129710700845000 = (68378106342683504000581 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X + frequencyEdge 1) = q11EdgeS005G025082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082F01LogArgument_exact : q11EdgeS005G025082F01U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082F01LogArgument := by
  have hBridge1 : q11EdgeS005G025082F01U = N3.frac (68378106342683504000581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68378106342683504000581 : Int) * (68378106342683504000581 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (4675565427011334039438287273288214231648337561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F01U * q11EdgeS005G025082F01U) = N3.frac (4675565427011334039438287273288214231648337561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01U ^ 2) = (q11EdgeS005G025082F01U * q11EdgeS005G025082F01U) := pow_two q11EdgeS005G025082F01U
  have hBridge8 : (q11EdgeS005G025082F01U ^ 2) = N3.frac (4675565427011334039438287273288214231648337561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4675565427011334039438287273288214231648337561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (5624424021883413470944609773288214231648337561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082F01U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (5624424021883413470944609773288214231648337561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082F01LogArgument = N3.frac (5624424021883413470944609773288214231648337561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5624424021883413470944609773288214231648337561 : Int) * 1696423511711205025198814693701083714025000000 = (5624424021883413470944609773288214231648337561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082F01U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082F01AtanArgument_exact : q11EdgeS005G025082F01U / q11EdgeS005G025082Y = q11EdgeS005G025082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G025082F01U = N3.frac (68378106342683504000581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68378106342683504000581 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (68378106342683504000581 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F01U / q11EdgeS005G025082Y) = N3.frac (68378106342683504000581) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082F01AtanArgument = N3.frac (68378106342683504000581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68378106342683504000581 : Int) * 30803548413650000000000 = (68378106342683504000581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F01U / q11EdgeS005G025082Y) = q11EdgeS005G025082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082F01LogK : Int := 2
def q11EdgeS005G025082F01LogDown : Rat := ((455673330459 : Rat) / 549755813888)
def q11EdgeS005G025082F01LogUp : Rat := ((911346660919 : Rat) / 1099511627776)
def q11EdgeS005G025082F01LogY : Rat := ((-94082483429 : Rat) / 1005429144347)
theorem q11EdgeS005G025082F01LogK_exact : logRed q11EdgeS005G025082F01LogArgument = q11EdgeS005G025082F01LogK := by
  have hBridge1 : q11EdgeS005G025082F01LogArgument = N3.frac (5624424021883413470944609773288214231648337561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-430095552875379488367509229719018410030439959 : Int) * 5624424021883413470944609773288214231648337561 + (1425964532204222131892788364882043993184907751 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082F01LogArgument.num = (5624424021883413470944609773288214231648337561 : Int) ∧ q11EdgeS005G025082F01LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (-430095552875379488367509229719018410030439959) (1425964532204222131892788364882043993184907751) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 5624424021883413470944609773288214231648337561 := by decide +kernel
  have hInt6 : (5624424021883413470944609773288214231648337561 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5624424021883413470944609773288214231648337561 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hInt9 : (1696423511711205025198814693701083714025000000 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1696423511711205025198814693701083714025000000 = 150 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3392847023422410050397629387402167428050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5624424021883413470944609773288214231648337561 : Int) * 1 * (3392847023422410050397629387402167428050000000 : Int) = (5624424021883413470944609773288214231648337561 : Int) * 1696423511711205025198814693701083714025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F01LogArgument / pow2z (1 : Int)) = N3.frac (5624424021883413470944609773288214231648337561) (3392847023422410050397629387402167428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3392847023422410050397629387402167428050000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3392847023422410050397629387402167428050000000 < (5624424021883413470944609773288214231648337561 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G025082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (151 : Int) - 150 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5624424021883413470944609773288214231648337561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G025082F01LogArgument (1) he hBridge42
theorem q11EdgeS005G025082F01LogDown_exact : rdn (q11EdgeS005G025082F01LogArgument / pow2z q11EdgeS005G025082F01LogK) = q11EdgeS005G025082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F01LogArgument = N3.frac (5624424021883413470944609773288214231648337561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6785694046844820100795258774804334856100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5624424021883413470944609773288214231648337561 : Int) * 1 * (6785694046844820100795258774804334856100000000 : Int) = (5624424021883413470944609773288214231648337561 : Int) * 1696423511711205025198814693701083714025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F01LogArgument / pow2z q11EdgeS005G025082F01LogK) = N3.frac (5624424021883413470944609773288214231648337561) (6785694046844820100795258774804334856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6785694046844820100795258774804334856100000000 : Nat) := by decide +kernel
  have hInt17 : (911346660918 : Int) * 6785694046844820100795258774804334856100000000 ≤ (5624424021883413470944609773288214231648337561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5624424021883413470944609773288214231648337561 : Int) * 1099511627776 < ((911346660918 : Int)+1) * 6785694046844820100795258774804334856100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082F01LogArgument / pow2z q11EdgeS005G025082F01LogK)) = N3.frac (911346660918) 1099511627776 := root129_rdn_cert (911346660918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F01LogDown = N3.frac (455673330459) (549755813888) := by simp only [q11EdgeS005G025082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (911346660918 : Int) * 549755813888 = (455673330459 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082F01LogArgument / pow2z q11EdgeS005G025082F01LogK)) = q11EdgeS005G025082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F01LogUp_exact : rup (q11EdgeS005G025082F01LogArgument / pow2z q11EdgeS005G025082F01LogK) = q11EdgeS005G025082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F01LogArgument = N3.frac (5624424021883413470944609773288214231648337561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6785694046844820100795258774804334856100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5624424021883413470944609773288214231648337561 : Int) * 1 * (6785694046844820100795258774804334856100000000 : Int) = (5624424021883413470944609773288214231648337561 : Int) * 1696423511711205025198814693701083714025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F01LogArgument / pow2z q11EdgeS005G025082F01LogK) = N3.frac (5624424021883413470944609773288214231648337561) (6785694046844820100795258774804334856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6785694046844820100795258774804334856100000000 : Nat) := by decide +kernel
  have hInt17 : ((911346660919 : Int)-1) * 6785694046844820100795258774804334856100000000 < (5624424021883413470944609773288214231648337561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5624424021883413470944609773288214231648337561 : Int) * 1099511627776 ≤ (911346660919 : Int) * 6785694046844820100795258774804334856100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082F01LogArgument / pow2z q11EdgeS005G025082F01LogK)) = N3.frac (911346660919) 1099511627776 := root129_rup_cert (911346660919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F01LogUp = N3.frac (911346660919) (1099511627776) := by simp only [q11EdgeS005G025082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (911346660919 : Int) * 1099511627776 = (911346660919 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082F01LogArgument / pow2z q11EdgeS005G025082F01LogK)) = q11EdgeS005G025082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F01LogY_exact : logCoordinate q11EdgeS005G025082F01LogDown = q11EdgeS005G025082F01LogY := by
  have hBridge1 : q11EdgeS005G025082F01LogDown = N3.frac (455673330459) (549755813888) := by simp only [q11EdgeS005G025082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((455673330459 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-94082483429 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082F01LogDown - (1 : Rat)) = N3.frac (-94082483429) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((455673330459 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1005429144347 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F01LogDown + (1 : Rat)) = N3.frac (1005429144347) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-94082483429 : Int) * 549755813888 * (1005429144347 : Int) = (-94082483429 : Int) * 549755813888 * (1005429144347 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082F01LogDown - (1 : Rat)) / (q11EdgeS005G025082F01LogDown + (1 : Rat))) = N3.frac (-94082483429) (1005429144347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082F01LogDown = ((q11EdgeS005G025082F01LogDown - (1 : Rat)) / (q11EdgeS005G025082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082F01LogDown = N3.frac (-94082483429) (1005429144347) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-94082483429 : Int) * 1005429144347 = (-94082483429 : Int) * 1005429144347 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082F01LogDown = q11EdgeS005G025082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082F01LogH0 : Rat := ((333501410968128212083730642724211402926035203117582442059403797949305244036354207211433243352418669154990712219584862834852 : Rat) / 332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435)
def q11EdgeS005G025082F01LogH1 : Rat := ((110227773469237572116553109040987105190183499263770658147320793210517753509944249581406593395640937 : Rat) / 328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715)
def q11EdgeS005G025082F01LogH2 : Rat := ((65490104333395215649862707333284400511723037009455941328654984530703665952 : Rat) / 325401367351490543640946121418790136891871752127054735826019387280032167635)
def q11EdgeS005G025082F01LogH3 : Rat := ((9260130584104128711925785533492342498646703893085 : Rat) / 64379326537019620071465841895082849996194572442703)
def q11EdgeS005G025082F01LogH4 : Rat := ((1018129911865387156272988 : Rat) / 9097989878721065058507681)
def q11EdgeS005G025082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F01LogP1 : Rat := ((8851513688168059598041 : Rat) / 1010887764302340562056409)
def q11EdgeS005G025082F01LogP2 : Rat := ((78349294571826525008947622998909702491037681 : Rat) / 1021894072016184445578822887223537301526897975281)
def q11EdgeS005G025082F01LogP3 : Rat := ((693509853360833936230711276446098412125046902277176217073844782921 : Rat) / 1033020213814255694098241655297746466323402387704935669288950435809625929)
def q11EdgeS005G025082F01LogP4 : Rat := ((6138611959902845376834354593694077252878975153292887398442170845422575438080128161857761 : Rat) / 1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961)
def q11EdgeS005G025082F01LogP5 : Rat := ((54336007789432195661707755198171760094443574473225133154636014128418924076244018038388996824164147501476246201 : Rat) / 1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049)
def q11EdgeS005G025082F01LogP6 : Rat := ((480955916708565389275745032362901156405236646492949326947408763910328327089191162630030381766239888881634245639911031678649613292241 : Rat) / 1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041)
theorem q11EdgeS005G025082F01LogH6_exact : hsum (q11EdgeS005G025082F01LogY ^ 2) 6 0 = q11EdgeS005G025082F01LogH6 := by
  have hBridge1 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge8 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082F01LogH5_exact : hsum (q11EdgeS005G025082F01LogY ^ 2) 5 1 = q11EdgeS005G025082F01LogH5 := by
  have hBridge1 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge8 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8851513688168059598041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1010887764302340562056409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH6)) = q11EdgeS005G025082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 5 0 q11EdgeS005G025082F01LogH6 q11EdgeS005G025082F01LogH5 q11EdgeS005G025082F01LogH6_exact hBridge32
theorem q11EdgeS005G025082F01LogH4_exact : hsum (q11EdgeS005G025082F01LogY ^ 2) 4 2 = q11EdgeS005G025082F01LogH4 := by
  have hBridge1 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge8 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F01LogH4 = N3.frac (1018129911865387156272988) (9097989878721065058507681) := by simp only [q11EdgeS005G025082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8851513688168059598041 : Int) * (1 : Int) * (1010887764302340562056409 : Int) = (804683062560732690731 : Int) * 1010887764302340562056409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH5) = N3.frac (804683062560732690731) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9097989878721065058507681 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1010887764302340562056409 + (804683062560732690731 : Int) * 9) * (9097989878721065058507681 : Int) = (1018129911865387156272988 : Int) * 9 * 1010887764302340562056409 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH5)) = N3.frac (1018129911865387156272988) (9097989878721065058507681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9097989878721065058507681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9097989878721065058507681 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1018129911865387156272988 : Int) * 9097989878721065058507681 = (1018129911865387156272988 : Int) * 9097989878721065058507681 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH5)) = q11EdgeS005G025082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 4 1 q11EdgeS005G025082F01LogH5 q11EdgeS005G025082F01LogH4 q11EdgeS005G025082F01LogH5_exact hBridge32
theorem q11EdgeS005G025082F01LogH3_exact : hsum (q11EdgeS005G025082F01LogY ^ 2) 3 3 = q11EdgeS005G025082F01LogH3 := by
  have hBridge1 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge8 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F01LogH3 = N3.frac (9260130584104128711925785533492342498646703893085) (64379326537019620071465841895082849996194572442703) := by simp only [q11EdgeS005G025082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F01LogH4 = N3.frac (1018129911865387156272988) (9097989878721065058507681) := by simp only [q11EdgeS005G025082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9097989878721065058507681 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9197046648145660010209405985011835713742081777529 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8851513688168059598041 : Int) * (1018129911865387156272988 : Int) * (9197046648145660010209405985011835713742081777529 : Int) = (9011990851209814530911364068643826414946016508 : Int) * 1010887764302340562056409 * 9097989878721065058507681 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH4) = N3.frac (9011990851209814530911364068643826414946016508) (9197046648145660010209405985011835713742081777529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9197046648145660010209405985011835713742081777529 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (64379326537019620071465841895082849996194572442703 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9197046648145660010209405985011835713742081777529 + (9011990851209814530911364068643826414946016508 : Int) * 7) * (64379326537019620071465841895082849996194572442703 : Int) = (9260130584104128711925785533492342498646703893085 : Int) * 7 * 9197046648145660010209405985011835713742081777529 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH4)) = N3.frac (9260130584104128711925785533492342498646703893085) (64379326537019620071465841895082849996194572442703) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64379326537019620071465841895082849996194572442703 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (64379326537019620071465841895082849996194572442703 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9260130584104128711925785533492342498646703893085 : Int) * 64379326537019620071465841895082849996194572442703 = (9260130584104128711925785533492342498646703893085 : Int) * 64379326537019620071465841895082849996194572442703 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH4)) = q11EdgeS005G025082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 3 2 q11EdgeS005G025082F01LogH4 q11EdgeS005G025082F01LogH3 q11EdgeS005G025082F01LogH4_exact hBridge32
theorem q11EdgeS005G025082F01LogH2_exact : hsum (q11EdgeS005G025082F01LogY ^ 2) 2 4 = q11EdgeS005G025082F01LogH2 := by
  have hBridge1 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge8 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F01LogH2 = N3.frac (65490104333395215649862707333284400511723037009455941328654984530703665952) (325401367351490543640946121418790136891871752127054735826019387280032167635) := by simp only [q11EdgeS005G025082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F01LogH3 = N3.frac (9260130584104128711925785533492342498646703893085) (64379326537019620071465841895082849996194572442703) := by simp only [q11EdgeS005G025082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64379326537019620071465841895082849996194572442703 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65080273470298108728189224283758027378374350425410947165203877456006433527 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8851513688168059598041 : Int) * (9260130584104128711925785533492342498646703893085 : Int) * (65080273470298108728189224283758027378374350425410947165203877456006433527 : Int) = (81966172619421384334696609905274626669737316808998832690221414939446485 : Int) * 1010887764302340562056409 * 64379326537019620071465841895082849996194572442703 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH3) = N3.frac (81966172619421384334696609905274626669737316808998832690221414939446485) (65080273470298108728189224283758027378374350425410947165203877456006433527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65080273470298108728189224283758027378374350425410947165203877456006433527 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (325401367351490543640946121418790136891871752127054735826019387280032167635 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65080273470298108728189224283758027378374350425410947165203877456006433527 + (81966172619421384334696609905274626669737316808998832690221414939446485 : Int) * 5) * (325401367351490543640946121418790136891871752127054735826019387280032167635 : Int) = (65490104333395215649862707333284400511723037009455941328654984530703665952 : Int) * 5 * 65080273470298108728189224283758027378374350425410947165203877456006433527 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH3)) = N3.frac (65490104333395215649862707333284400511723037009455941328654984530703665952) (325401367351490543640946121418790136891871752127054735826019387280032167635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325401367351490543640946121418790136891871752127054735826019387280032167635 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (325401367351490543640946121418790136891871752127054735826019387280032167635 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65490104333395215649862707333284400511723037009455941328654984530703665952 : Int) * 325401367351490543640946121418790136891871752127054735826019387280032167635 = (65490104333395215649862707333284400511723037009455941328654984530703665952 : Int) * 325401367351490543640946121418790136891871752127054735826019387280032167635 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH3)) = q11EdgeS005G025082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 2 3 q11EdgeS005G025082F01LogH3 q11EdgeS005G025082F01LogH2 q11EdgeS005G025082F01LogH3_exact hBridge32
theorem q11EdgeS005G025082F01LogH1_exact : hsum (q11EdgeS005G025082F01LogY ^ 2) 1 5 = q11EdgeS005G025082F01LogH1 := by
  have hBridge1 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge8 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F01LogH1 = N3.frac (110227773469237572116553109040987105190183499263770658147320793210517753509944249581406593395640937) (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715) := by simp only [q11EdgeS005G025082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F01LogH2 = N3.frac (65490104333395215649862707333284400511723037009455941328654984530703665952) (325401367351490543640946121418790136891871752127054735826019387280032167635) := by simp only [q11EdgeS005G025082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (325401367351490543640946121418790136891871752127054735826019387280032167635 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8851513688168059598041 : Int) * (65490104333395215649862707333284400511723037009455941328654984530703665952 : Int) * (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 : Int) = (579686554946602107448405121476213288317658465924465678411643434418744791621308682098778257600032 : Int) * 1010887764302340562056409 * 325401367351490543640946121418790136891871752127054735826019387280032167635 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH2) = N3.frac (579686554946602107448405121476213288317658465924465678411643434418744791621308682098778257600032) (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 + (579686554946602107448405121476213288317658465924465678411643434418744791621308682098778257600032 : Int) * 3) * (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 : Int) = (110227773469237572116553109040987105190183499263770658147320793210517753509944249581406593395640937 : Int) * 3 * 328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH2)) = N3.frac (110227773469237572116553109040987105190183499263770658147320793210517753509944249581406593395640937) (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (110227773469237572116553109040987105190183499263770658147320793210517753509944249581406593395640937 : Int) * 328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 = (110227773469237572116553109040987105190183499263770658147320793210517753509944249581406593395640937 : Int) * 328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH2)) = q11EdgeS005G025082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 1 4 q11EdgeS005G025082F01LogH2 q11EdgeS005G025082F01LogH1 q11EdgeS005G025082F01LogH2_exact hBridge32
theorem q11EdgeS005G025082F01LogH0_exact : hsum (q11EdgeS005G025082F01LogY ^ 2) 0 6 = q11EdgeS005G025082F01LogH0 := by
  have hBridge1 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge8 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F01LogH0 = N3.frac (333501410968128212083730642724211402926035203117582442059403797949305244036354207211433243352418669154990712219584862834852) (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435) := by simp only [q11EdgeS005G025082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F01LogH1 = N3.frac (110227773469237572116553109040987105190183499263770658147320793210517753509944249581406593395640937) (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715) := by simp only [q11EdgeS005G025082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8851513688168059598041 : Int) * (110227773469237572116553109040987105190183499263770658147320793210517753509944249581406593395640937 : Int) * (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 : Int) = (975682645679244451815751446503896579730262222857130326829078837872164115028322464835084279215936727982104197153784604417 : Int) * 1010887764302340562056409 * 328944260742872910027314111758532675705597522393538577406727449328297026154968822697923445414122715 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH1) = N3.frac (975682645679244451815751446503896579730262222857130326829078837872164115028322464835084279215936727982104197153784604417) (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 + (975682645679244451815751446503896579730262222857130326829078837872164115028322464835084279215936727982104197153784604417 : Int) * 1) * (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 : Int) = (333501410968128212083730642724211402926035203117582442059403797949305244036354207211433243352418669154990712219584862834852 : Int) * 1 * 332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH1)) = N3.frac (333501410968128212083730642724211402926035203117582442059403797949305244036354207211433243352418669154990712219584862834852) (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (333501410968128212083730642724211402926035203117582442059403797949305244036354207211433243352418669154990712219584862834852 : Int) * 332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 = (333501410968128212083730642724211402926035203117582442059403797949305244036354207211433243352418669154990712219584862834852 : Int) * 332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F01LogY ^ 2) * q11EdgeS005G025082F01LogH1)) = q11EdgeS005G025082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 0 5 q11EdgeS005G025082F01LogH1 q11EdgeS005G025082F01LogH0 q11EdgeS005G025082F01LogH1_exact hBridge32
theorem q11EdgeS005G025082F01LogP0_exact : (q11EdgeS005G025082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F01LogP0 := by
  have hBridge1 : q11EdgeS005G025082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082F01LogP1_exact : (q11EdgeS005G025082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F01LogP1 := by
  have hBridge1 : q11EdgeS005G025082F01LogP1 = N3.frac (8851513688168059598041) (1010887764302340562056409) := by simp only [q11EdgeS005G025082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge10 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8851513688168059598041 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1 * 1010887764302340562056409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F01LogP0 * (q11EdgeS005G025082F01LogY ^ 2)) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8851513688168059598041 : Int) * 1010887764302340562056409 = (8851513688168059598041 : Int) * 1010887764302340562056409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F01LogP0 * (q11EdgeS005G025082F01LogY ^ 2)) = q11EdgeS005G025082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 0 q11EdgeS005G025082F01LogP0 q11EdgeS005G025082F01LogP1 q11EdgeS005G025082F01LogP0_exact hBridge19
theorem q11EdgeS005G025082F01LogP2_exact : (q11EdgeS005G025082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F01LogP2 := by
  have hBridge1 : q11EdgeS005G025082F01LogP2 = N3.frac (78349294571826525008947622998909702491037681) (1021894072016184445578822887223537301526897975281) := by simp only [q11EdgeS005G025082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F01LogP1 = N3.frac (8851513688168059598041) (1010887764302340562056409) := by simp only [q11EdgeS005G025082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge10 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge9.trans hBridge8
  have hInt11 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1021894072016184445578822887223537301526897975281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8851513688168059598041 : Int) * (8851513688168059598041 : Int) * (1021894072016184445578822887223537301526897975281 : Int) = (78349294571826525008947622998909702491037681 : Int) * 1010887764302340562056409 * 1010887764302340562056409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F01LogP1 * (q11EdgeS005G025082F01LogY ^ 2)) = N3.frac (78349294571826525008947622998909702491037681) (1021894072016184445578822887223537301526897975281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1021894072016184445578822887223537301526897975281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1021894072016184445578822887223537301526897975281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78349294571826525008947622998909702491037681 : Int) * 1021894072016184445578822887223537301526897975281 = (78349294571826525008947622998909702491037681 : Int) * 1021894072016184445578822887223537301526897975281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F01LogP1 * (q11EdgeS005G025082F01LogY ^ 2)) = q11EdgeS005G025082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 1 q11EdgeS005G025082F01LogP1 q11EdgeS005G025082F01LogP2 q11EdgeS005G025082F01LogP1_exact hBridge19
theorem q11EdgeS005G025082F01LogP3_exact : (q11EdgeS005G025082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F01LogP3 := by
  have hBridge1 : q11EdgeS005G025082F01LogP3 = N3.frac (693509853360833936230711276446098412125046902277176217073844782921) (1033020213814255694098241655297746466323402387704935669288950435809625929) := by simp only [q11EdgeS005G025082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F01LogP2 = N3.frac (78349294571826525008947622998909702491037681) (1021894072016184445578822887223537301526897975281) := by simp only [q11EdgeS005G025082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge10 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge9.trans hBridge8
  have hInt11 : (1021894072016184445578822887223537301526897975281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1033020213814255694098241655297746466323402387704935669288950435809625929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78349294571826525008947622998909702491037681 : Int) * (8851513688168059598041 : Int) * (1033020213814255694098241655297746466323402387704935669288950435809625929 : Int) = (693509853360833936230711276446098412125046902277176217073844782921 : Int) * 1021894072016184445578822887223537301526897975281 * 1010887764302340562056409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F01LogP2 * (q11EdgeS005G025082F01LogY ^ 2)) = N3.frac (693509853360833936230711276446098412125046902277176217073844782921) (1033020213814255694098241655297746466323402387704935669288950435809625929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1033020213814255694098241655297746466323402387704935669288950435809625929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1033020213814255694098241655297746466323402387704935669288950435809625929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (693509853360833936230711276446098412125046902277176217073844782921 : Int) * 1033020213814255694098241655297746466323402387704935669288950435809625929 = (693509853360833936230711276446098412125046902277176217073844782921 : Int) * 1033020213814255694098241655297746466323402387704935669288950435809625929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F01LogP2 * (q11EdgeS005G025082F01LogY ^ 2)) = q11EdgeS005G025082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 2 q11EdgeS005G025082F01LogP2 q11EdgeS005G025082F01LogP3 q11EdgeS005G025082F01LogP2_exact hBridge19
theorem q11EdgeS005G025082F01LogP4_exact : (q11EdgeS005G025082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F01LogP4 := by
  have hBridge1 : q11EdgeS005G025082F01LogP4 = N3.frac (6138611959902845376834354593694077252878975153292887398442170845422575438080128161857761) (1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961) := by simp only [q11EdgeS005G025082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F01LogP3 = N3.frac (693509853360833936230711276446098412125046902277176217073844782921) (1033020213814255694098241655297746466323402387704935669288950435809625929) := by simp only [q11EdgeS005G025082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge10 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge9.trans hBridge8
  have hInt11 : (1033020213814255694098241655297746466323402387704935669288950435809625929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (693509853360833936230711276446098412125046902277176217073844782921 : Int) * (8851513688168059598041 : Int) * (1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961 : Int) = (6138611959902845376834354593694077252878975153292887398442170845422575438080128161857761 : Int) * 1033020213814255694098241655297746466323402387704935669288950435809625929 * 1010887764302340562056409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F01LogP3 * (q11EdgeS005G025082F01LogY ^ 2)) = N3.frac (6138611959902845376834354593694077252878975153292887398442170845422575438080128161857761) (1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6138611959902845376834354593694077252878975153292887398442170845422575438080128161857761 : Int) * 1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961 = (6138611959902845376834354593694077252878975153292887398442170845422575438080128161857761 : Int) * 1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F01LogP3 * (q11EdgeS005G025082F01LogY ^ 2)) = q11EdgeS005G025082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 3 q11EdgeS005G025082F01LogP3 q11EdgeS005G025082F01LogP4 q11EdgeS005G025082F01LogP3_exact hBridge19
theorem q11EdgeS005G025082F01LogP5_exact : (q11EdgeS005G025082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F01LogP5 := by
  have hBridge1 : q11EdgeS005G025082F01LogP5 = N3.frac (54336007789432195661707755198171760094443574473225133154636014128418924076244018038388996824164147501476246201) (1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049) := by simp only [q11EdgeS005G025082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F01LogP4 = N3.frac (6138611959902845376834354593694077252878975153292887398442170845422575438080128161857761) (1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961) := by simp only [q11EdgeS005G025082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge10 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge9.trans hBridge8
  have hInt11 : (1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6138611959902845376834354593694077252878975153292887398442170845422575438080128161857761 : Int) * (8851513688168059598041 : Int) * (1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049 : Int) = (54336007789432195661707755198171760094443574473225133154636014128418924076244018038388996824164147501476246201 : Int) * 1044267494421818761991473370662008494303484198074725642561039521677133416364980389517217287028961 * 1010887764302340562056409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F01LogP4 * (q11EdgeS005G025082F01LogY ^ 2)) = N3.frac (54336007789432195661707755198171760094443574473225133154636014128418924076244018038388996824164147501476246201) (1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54336007789432195661707755198171760094443574473225133154636014128418924076244018038388996824164147501476246201 : Int) * 1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049 = (54336007789432195661707755198171760094443574473225133154636014128418924076244018038388996824164147501476246201 : Int) * 1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F01LogP4 * (q11EdgeS005G025082F01LogY ^ 2)) = q11EdgeS005G025082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 4 q11EdgeS005G025082F01LogP4 q11EdgeS005G025082F01LogP5 q11EdgeS005G025082F01LogP4_exact hBridge19
theorem q11EdgeS005G025082F01LogP6_exact : (q11EdgeS005G025082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F01LogP6 := by
  have hBridge1 : q11EdgeS005G025082F01LogP6 = N3.frac (480955916708565389275745032362901156405236646492949326947408763910328327089191162630030381766239888881634245639911031678649613292241) (1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041) := by simp only [q11EdgeS005G025082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F01LogP5 = N3.frac (54336007789432195661707755198171760094443574473225133154636014128418924076244018038388996824164147501476246201) (1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049) := by simp only [q11EdgeS005G025082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge10 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge9.trans hBridge8
  have hInt11 : (1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54336007789432195661707755198171760094443574473225133154636014128418924076244018038388996824164147501476246201 : Int) * (8851513688168059598041 : Int) * (1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041 : Int) = (480955916708565389275745032362901156405236646492949326947408763910328327089191162630030381766239888881634245639911031678649613292241 : Int) * 1055637232769679262323539337389547639194618859983254957881189584480739936258177411893962409756199150561932088960098661049 * 1010887764302340562056409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F01LogP5 * (q11EdgeS005G025082F01LogY ^ 2)) = N3.frac (480955916708565389275745032362901156405236646492949326947408763910328327089191162630030381766239888881634245639911031678649613292241) (1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (480955916708565389275745032362901156405236646492949326947408763910328327089191162630030381766239888881634245639911031678649613292241 : Int) * 1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041 = (480955916708565389275745032362901156405236646492949326947408763910328327089191162630030381766239888881634245639911031678649613292241 : Int) * 1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F01LogP5 * (q11EdgeS005G025082F01LogY ^ 2)) = q11EdgeS005G025082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01LogY ^ 2) 5 q11EdgeS005G025082F01LogP5 q11EdgeS005G025082F01LogP6 q11EdgeS005G025082F01LogP5_exact hBridge19
def q11EdgeS005G025082F01LogPositive : QI := ⟨((1317870600137 : Rat) / 1099511627776), ((1317870600139 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082F01LogPositive_exact : logPos q11EdgeS005G025082F01LogArgument q11EdgeS005G025082F01LogK = q11EdgeS005G025082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082F01LogArgument q11EdgeS005G025082F01LogK q11EdgeS005G025082F01LogDown q11EdgeS005G025082F01LogUp q11EdgeS005G025082F01LogY q11EdgeS005G025082F01LogH0 q11EdgeS005G025082F01LogP6 q11EdgeS005G025082F01LogPositive
    q11EdgeS005G025082F01LogDown_exact q11EdgeS005G025082F01LogUp_exact q11EdgeS005G025082F01LogY_exact q11EdgeS005G025082F01LogH0_exact q11EdgeS005G025082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F01LogDown = N3.frac (455673330459) (549755813888) := by simp only [q11EdgeS005G025082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F01LogUp = N3.frac (911346660919) (1099511627776) := by simp only [q11EdgeS005G025082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F01LogY = N3.frac (-94082483429) (1005429144347) := by simp only [q11EdgeS005G025082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082F01LogH0 = N3.frac (333501410968128212083730642724211402926035203117582442059403797949305244036354207211433243352418669154990712219584862834852) (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435) := by simp only [q11EdgeS005G025082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F01LogP6 = N3.frac (480955916708565389275745032362901156405236646492949326947408763910328327089191162630030381766239888881634245639911031678649613292241) (1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041) := by simp only [q11EdgeS005G025082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (455673330459 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1005429144347 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-94082483429 : Int) * 1 < (0 : Int) * 1005429144347 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082F01LogY) = N3.frac (94082483429) (1005429144347) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-94082483429) (1005429144347))
  have hInt18 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-94082483429 : Int) * (333501410968128212083730642724211402926035203117582442059403797949305244036354207211433243352418669154990712219584862834852 : Int) * (334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 : Int) = (-31376640970957041360514985754600138732881549109980599243595210454185174804113095773544100417043653847844647115048000666919201253667508 : Int) * 1005429144347 * 332525728322448967631914891277707506346304940894725311732574719111433079921325884746598159073202732427008608022431078230435 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0) = N3.frac (-31376640970957041360514985754600138732881549109980599243595210454185174804113095773544100417043653847844647115048000666919201253667508) (334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-31376640970957041360514985754600138732881549109980599243595210454185174804113095773544100417043653847844647115048000666919201253667508 : Int) * (334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 : Int) = (-62753281941914082721029971509200277465763098219961198487190420908370349608226191547088200834087307695689294230096001333838402507335016 : Int) * 1 * 334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) = N3.frac (-62753281941914082721029971509200277465763098219961198487190420908370349608226191547088200834087307695689294230096001333838402507335016) (334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1072924369093680784310933625972572432951285282478898491582495129651466786542421177782143008588007946432400045485281308713493193422425922100942476705329129227 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (94082483429 : Int) * (480955916708565389275745032362901156405236646492949326947408763910328327089191162630030381766239888881634245639911031678649613292241 : Int) * (1072924369093680784310933625972572432951285282478898491582495129651466786542421177782143008588007946432400045485281308713493193422425922100942476705329129227 : Int) = (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389 : Int) * 1005429144347 * 1067130762148850550770669210733710556560798996843382968096895786543704912349104904399910260370609553450340932665477822153295756399152374909113041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) = N3.frac (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389) (1072924369093680784310933625972572432951285282478898491582495129651466786542421177782143008588007946432400045485281308713493193422425922100942476705329129227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1005429144347 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-94082483429 : Int) * (-94082483429 : Int) * (1010887764302340562056409 : Int) = (8851513688168059598041 : Int) * 1005429144347 * 1005429144347 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) = N3.frac (8851513688168059598041) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082F01LogY ^ 2) = (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogY) := pow_two q11EdgeS005G025082F01LogY
  have hBridge39 : (q11EdgeS005G025082F01LogY ^ 2) = N3.frac (8851513688168059598041) (1010887764302340562056409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1010887764302340562056409 - (8851513688168059598041 : Int) * 1) * (1010887764302340562056409 : Int) = (1002036250614172502458368 : Int) * 1 * 1010887764302340562056409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2)) = N3.frac (1002036250614172502458368) (1010887764302340562056409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1072924369093680784310933625972572432951285282478898491582495129651466786542421177782143008588007946432400045485281308713493193422425922100942476705329129227 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1010887764302340562056409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1063529651821624268693207282892396855112718503143907136905908357404914014938096634616332978792009110012424516658491428464356106716754373832055686617685295104 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1002036250614172502458368 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389 : Int) * 1010887764302340562056409 * (1063529651821624268693207282892396855112718503143907136905908357404914014938096634616332978792009110012424516658491428464356106716754373832055686617685295104 : Int) = (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389 : Int) * 1072924369093680784310933625972572432951285282478898491582495129651466786542421177782143008588007946432400045485281308713493193422425922100942476705329129227 * (1002036250614172502458368 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))) = N3.frac (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389) (1063529651821624268693207282892396855112718503143907136905908357404914014938096634616332978792009110012424516658491428464356106716754373832055686617685295104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1063529651821624268693207282892396855112718503143907136905908357404914014938096634616332978792009110012424516658491428464356106716754373832055686617685295104 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (531764825910812134346603641446198427556359251571953568452954178702457007469048317308166489396004555006212258329245714232178053358377186916027843308842647552 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389 : Int) * (531764825910812134346603641446198427556359251571953568452954178702457007469048317308166489396004555006212258329245714232178053358377186916027843308842647552 : Int) = (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389 : Int) * 1 * 1063529651821624268693207282892396855112718503143907136905908357404914014938096634616332978792009110012424516658491428464356106716754373832055686617685295104 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2)))) = N3.frac (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389) (531764825910812134346603641446198427556359251571953568452954178702457007469048317308166489396004555006212258329245714232178053358377186916027843308842647552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G025082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G025082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G025082F01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((911346660919 : Int) * 549755813888 - (455673330459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082F01LogUp - q11EdgeS005G025082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (911346660918 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (455673330459 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (911346660918 : Int) = (1 : Int) * 1099511627776 * (455673330459 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F01LogUp - q11EdgeS005G025082F01LogDown) / q11EdgeS005G025082F01LogDown) = N3.frac (1) (911346660918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (531764825910812134346603641446198427556359251571953568452954178702457007469048317308166489396004555006212258329245714232178053358377186916027843308842647552 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-62753281941914082721029971509200277465763098219961198487190420908370349608226191547088200834087307695689294230096001333838402507335016 : Int) * 531764825910812134346603641446198427556359251571953568452954178702457007469048317308166489396004555006212258329245714232178053358377186916027843308842647552 - (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389 : Int) * 334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945) * (18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320 : Int) = (-3493392408379897371208986568741456238583388284513478934382430587795544715670887418335572769548018805710218699910980070563156410774312362805451647682374248831 : Int) * 334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 * 531764825910812134346603641446198427556359251571953568452954178702457007469048317308166489396004555006212258329245714232178053358377186916027843308842647552 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))))) = N3.frac (-3493392408379897371208986568741456238583388284513478934382430587795544715670887418335572769548018805710218699910980070563156410774312362805451647682374248831) (18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1774956598937838049138176674901670929381616001607739915452327371080970312253636465624411309133544867059462455894813537418959795717544702726457072812032000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3493392408379897371208986568741456238583388284513478934382430587795544715670887418335572769548018805710218699910980070563156410774312362805451647682374248831 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320) * (1774956598937838049138176674901670929381616001607739915452327371080970312253636465624411309133544867059462455894813537418959795717544702726457072812032000000000000000000000 : Int) = (2127456462640015926147418418442029335535133021108335943510769457210580337744400512242814307510464395082024989491275479130706527649894908703661689172392282147234486722651313 : Int) * 18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))))) + ((q11EdgeS005G025082F01LogK : Rat) * L2.lo)) = N3.frac (2127456462640015926147418418442029335535133021108335943510769457210580337744400512242814307510464395082024989491275479130706527649894908703661689172392282147234486722651313) (1774956598937838049138176674901670929381616001607739915452327371080970312253636465624411309133544867059462455894813537418959795717544702726457072812032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (531764825910812134346603641446198427556359251571953568452954178702457007469048317308166489396004555006212258329245714232178053358377186916027843308842647552 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-62753281941914082721029971509200277465763098219961198487190420908370349608226191547088200834087307695689294230096001333838402507335016 : Int) * 531764825910812134346603641446198427556359251571953568452954178702457007469048317308166489396004555006212258329245714232178053358377186916027843308842647552 + (45249527063813107458898216318911716761860614002496436017866288185082838075318119363153077450288808097345155257855845138940846295664522016774389 : Int) * 334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945) * (18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320 : Int) = (-3493392408376729904314519651219333363441064464340148691402255837274294075497931619670300501192598090288698483344165909695106501614586503564755131141200041601 : Int) * 334331058500602849237729687986472991661504448988922078780885439923452029690249550378514925996015617800949655396796398768006880943600945 * 531764825910812134346603641446198427556359251571953568452954178702457007469048317308166489396004555006212258329245714232178053358377186916027843308842647552 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))))) = N3.frac (-3493392408376729904314519651219333363441064464340148691402255837274294075497931619670300501192598090288698483344165909695106501614586503564755131141200041601) (18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (911346660918 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (6203922968959474900710375816872314988157524601672791631951132084861998420472230368595275709620053141739143013841199999375410622514400514020324838603164221440 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3493392408376729904314519651219333363441064464340148691402255837274294075497931619670300501192598090288698483344165909695106501614586503564755131141200041601 : Int) * 911346660918 + (1 : Int) * 18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320) * (6203922968959474900710375816872314988157524601672791631951132084861998420472230368595275709620053141739143013841199999375410622514400514020324838603164221440 : Int) = (-1164464136118769210950245977801950386146416163836886578032143137013061042579221417704882067726933936332910766484747146987925169582916500324224537975068127787 : Int) * 18611768906878424702131127450616944964472573805018374895853396254585995261416691105785827128860159425217429041523599998126231867543201542060974515809492664320 * 911346660918 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))))) + ((q11EdgeS005G025082F01LogUp - q11EdgeS005G025082F01LogDown) / q11EdgeS005G025082F01LogDown)) = N3.frac (-1164464136118769210950245977801950386146416163836886578032143137013061042579221417704882067726933936332910766484747146987925169582916500324224537975068127787) (6203922968959474900710375816872314988157524601672791631951132084861998420472230368595275709620053141739143013841199999375410622514400514020324838603164221440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6203922968959474900710375816872314988157524601672791631951132084861998420472230368595275709620053141739143013841199999375410622514400514020324838603164221440 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (591652199645946016379392224967223643127205333869246638484109123693656770751212155208137103044514955686487485298271179139653265239181567575485690937344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1164464136118769210950245977801950386146416163836886578032143137013061042579221417704882067726933936332910766484747146987925169582916500324224537975068127787 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6203922968959474900710375816872314988157524601672791631951132084861998420472230368595275709620053141739143013841199999375410622514400514020324838603164221440) * (591652199645946016379392224967223643127205333869246638484109123693656770751212155208137103044514955686487485298271179139653265239181567575485690937344000000000000000000000 : Int) = (709152154214088539637089612595623507656392366896343161050238045629082146327707134023835217476240079062727368943611644633592384321809517533541936599367789109621284501664709 : Int) * 6203922968959474900710375816872314988157524601672791631951132084861998420472230368595275709620053141739143013841199999375410622514400514020324838603164221440 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))))) + ((q11EdgeS005G025082F01LogUp - q11EdgeS005G025082F01LogDown) / q11EdgeS005G025082F01LogDown)) + ((q11EdgeS005G025082F01LogK : Rat) * L2.hi)) = N3.frac (709152154214088539637089612595623507656392366896343161050238045629082146327707134023835217476240079062727368943611644633592384321809517533541936599367789109621284501664709) (591652199645946016379392224967223643127205333869246638484109123693656770751212155208137103044514955686487485298271179139653265239181567575485690937344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1774956598937838049138176674901670929381616001607739915452327371080970312253636465624411309133544867059462455894813537418959795717544702726457072812032000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1317870600137 : Int) * 1774956598937838049138176674901670929381616001607739915452327371080970312253636465624411309133544867059462455894813537418959795717544702726457072812032000000000000000000000 ≤ (2127456462640015926147418418442029335535133021108335943510769457210580337744400512242814307510464395082024989491275479130706527649894908703661689172392282147234486722651313 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2127456462640015926147418418442029335535133021108335943510769457210580337744400512242814307510464395082024989491275479130706527649894908703661689172392282147234486722651313 : Int) * 1099511627776 < ((1317870600137 : Int)+1) * 1774956598937838049138176674901670929381616001607739915452327371080970312253636465624411309133544867059462455894813537418959795717544702726457072812032000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))))) + ((q11EdgeS005G025082F01LogK : Rat) * L2.lo))) = N3.frac (1317870600137) 1099511627776 := root129_rdn_cert (1317870600137 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (591652199645946016379392224967223643127205333869246638484109123693656770751212155208137103044514955686487485298271179139653265239181567575485690937344000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1317870600139 : Int)-1) * 591652199645946016379392224967223643127205333869246638484109123693656770751212155208137103044514955686487485298271179139653265239181567575485690937344000000000000000000000 < (709152154214088539637089612595623507656392366896343161050238045629082146327707134023835217476240079062727368943611644633592384321809517533541936599367789109621284501664709 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (709152154214088539637089612595623507656392366896343161050238045629082146327707134023835217476240079062727368943611644633592384321809517533541936599367789109621284501664709 : Int) * 1099511627776 ≤ (1317870600139 : Int) * 591652199645946016379392224967223643127205333869246638484109123693656770751212155208137103044514955686487485298271179139653265239181567575485690937344000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))))) + ((q11EdgeS005G025082F01LogUp - q11EdgeS005G025082F01LogDown) / q11EdgeS005G025082F01LogDown)) + ((q11EdgeS005G025082F01LogK : Rat) * L2.hi))) = N3.frac (1317870600139) 1099511627776 := root129_rup_cert (1317870600139 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082F01LogPositive.lo = N3.frac (1317870600137) (1099511627776) := by simp only [q11EdgeS005G025082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082F01LogPositive.hi = N3.frac (1317870600139) (1099511627776) := by simp only [q11EdgeS005G025082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1317870600137 : Int) * 1099511627776 = (1317870600137 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))))) + ((q11EdgeS005G025082F01LogK : Rat) * L2.lo))) = q11EdgeS005G025082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1317870600139 : Int) * 1099511627776 = (1317870600139 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082F01LogY * q11EdgeS005G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F01LogY) * q11EdgeS005G025082F01LogP6) / ((1 : Rat) - (q11EdgeS005G025082F01LogY ^ 2))))) + ((q11EdgeS005G025082F01LogUp - q11EdgeS005G025082F01LogDown) / q11EdgeS005G025082F01LogDown)) + ((q11EdgeS005G025082F01LogK : Rat) * L2.hi))) = q11EdgeS005G025082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082F01LogValue : QI := ⟨((1317870600137 : Rat) / 1099511627776), ((1317870600139 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082F01LogValue_exact : logI q11EdgeS005G025082F01LogArgument = q11EdgeS005G025082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082F01LogArgument q11EdgeS005G025082F01LogK q11EdgeS005G025082F01LogPositive q11EdgeS005G025082F01LogValue q11EdgeS005G025082F01LogK_exact q11EdgeS005G025082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F01LogArgument = N3.frac (5624424021883413470944609773288214231648337561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (5624424021883413470944609773288214231648337561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F01LogPositive.lo = N3.frac (1317870600137) (1099511627776) := by simp only [q11EdgeS005G025082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082F01LogPositive.hi = N3.frac (1317870600139) (1099511627776) := by simp only [q11EdgeS005G025082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082F01LogValue.lo = N3.frac (1317870600137) (1099511627776) := by simp only [q11EdgeS005G025082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082F01LogValue.hi = N3.frac (1317870600139) (1099511627776) := by simp only [q11EdgeS005G025082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1317870600137 : Int) * 1099511627776 = (1317870600137 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F01LogPositive.lo = q11EdgeS005G025082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1317870600139 : Int) * 1099511627776 = (1317870600139 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082F01LogPositive.hi = q11EdgeS005G025082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082F01AtanMagnitude : Rat := ((68378106342683504000581 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082F01AtanReduced : Rat := ((30803548413650000000000 : Rat) / 68378106342683504000581)
def q11EdgeS005G025082F01AtanRatio : Rat := ((-6771009515383504000581 : Rat) / 167559761099017008001162)
def q11EdgeS005G025082F01AtanDown : Rat := ((-44430737101 : Rat) / 1099511627776)
def q11EdgeS005G025082F01AtanUp : Rat := ((-11107684275 : Rat) / 274877906944)
def q11EdgeS005G025082F01AtanIndex : Nat := 2
theorem q11EdgeS005G025082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082F01AtanArgument = q11EdgeS005G025082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082F01AtanArgument = N3.frac (68378106342683504000581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 30803548413650000000000 ≤ (68378106342683504000581 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G025082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082F01AtanMagnitude = N3.frac (68378106342683504000581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (68378106342683504000581 : Int) * 30803548413650000000000 = (68378106342683504000581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082F01AtanArgument = q11EdgeS005G025082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082F01AtanMagnitude = q11EdgeS005G025082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G025082F01AtanMagnitude = N3.frac (68378106342683504000581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 30803548413650000000000 < (68378106342683504000581 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 30803548413650000000000 * (68378106342683504000581 : Int) = (30803548413650000000000 : Int) * 1 * (68378106342683504000581 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G025082F01AtanMagnitude) = N3.frac (30803548413650000000000) (68378106342683504000581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G025082F01AtanReduced = N3.frac (30803548413650000000000) (68378106342683504000581) := by simp only [q11EdgeS005G025082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (30803548413650000000000 : Int) * 68378106342683504000581 = (30803548413650000000000 : Int) * 68378106342683504000581 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G025082F01AtanMagnitude) = q11EdgeS005G025082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G025082F01AtanIndex_exact : atIdx q11EdgeS005G025082F01AtanReduced = q11EdgeS005G025082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G025082F01AtanReduced = N3.frac (30803548413650000000000) (68378106342683504000581) := by simp only [q11EdgeS005G025082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (68378106342683504000581 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 68378106342683504000581 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (68378106342683504000581 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 68378106342683504000581 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (68378106342683504000581 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (30803548413650000000000 : Int) * 8 < (5 : Int) * 68378106342683504000581 := by decide +kernel
  have hBridge37 : q11EdgeS005G025082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G025082F01AtanIndex]
theorem q11EdgeS005G025082F01AtanRatio_exact : (q11EdgeS005G025082F01AtanReduced - (q11EdgeS005G025082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082F01AtanReduced * ((q11EdgeS005G025082F01AtanIndex : Rat) / 4)) = q11EdgeS005G025082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G025082F01AtanReduced = N3.frac (30803548413650000000000) (68378106342683504000581) := by simp only [q11EdgeS005G025082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G025082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G025082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (136756212685367008001162 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((30803548413650000000000 : Int) * 2 - (1 : Int) * 68378106342683504000581) * (136756212685367008001162 : Int) = (-6771009515383504000581 : Int) * 68378106342683504000581 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082F01AtanReduced - ((q11EdgeS005G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6771009515383504000581) (136756212685367008001162) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30803548413650000000000 : Int) * (1 : Int) * (68378106342683504000581 : Int) = (15401774206825000000000 : Int) * 68378106342683504000581 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F01AtanReduced * ((q11EdgeS005G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (15401774206825000000000) (68378106342683504000581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 68378106342683504000581 + (15401774206825000000000 : Int) * 1) * (68378106342683504000581 : Int) = (83779880549508504000581 : Int) * 1 * 68378106342683504000581 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082F01AtanReduced * ((q11EdgeS005G025082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (83779880549508504000581) (68378106342683504000581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136756212685367008001162 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (68378106342683504000581 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (167559761099017008001162 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (83779880549508504000581 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-6771009515383504000581 : Int) * 68378106342683504000581 * (167559761099017008001162 : Int) = (-6771009515383504000581 : Int) * 136756212685367008001162 * (83779880549508504000581 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082F01AtanReduced - ((q11EdgeS005G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F01AtanReduced * ((q11EdgeS005G025082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6771009515383504000581) (167559761099017008001162) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082F01AtanRatio = N3.frac (-6771009515383504000581) (167559761099017008001162) := by simp only [q11EdgeS005G025082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (167559761099017008001162 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (167559761099017008001162 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-6771009515383504000581 : Int) * 167559761099017008001162 = (-6771009515383504000581 : Int) * 167559761099017008001162 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082F01AtanReduced - ((q11EdgeS005G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F01AtanReduced * ((q11EdgeS005G025082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082F01AtanDown_exact : rdn q11EdgeS005G025082F01AtanRatio = q11EdgeS005G025082F01AtanDown := by
  have hBridge1 : q11EdgeS005G025082F01AtanRatio = N3.frac (-6771009515383504000581) (167559761099017008001162) := by simp only [q11EdgeS005G025082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (167559761099017008001162 : Nat) := by decide +kernel
  have hInt3 : (-44430737101 : Int) * 167559761099017008001162 ≤ (-6771009515383504000581 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6771009515383504000581 : Int) * 1099511627776 < ((-44430737101 : Int)+1) * 167559761099017008001162 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082F01AtanRatio) = N3.frac (-44430737101) 1099511627776 := root129_rdn_cert (-44430737101 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-44430737101 : Int) * 1099511627776 = (-44430737101 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082F01AtanRatio) = q11EdgeS005G025082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082F01AtanUp_exact : rup q11EdgeS005G025082F01AtanRatio = q11EdgeS005G025082F01AtanUp := by
  have hBridge1 : q11EdgeS005G025082F01AtanRatio = N3.frac (-6771009515383504000581) (167559761099017008001162) := by simp only [q11EdgeS005G025082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (167559761099017008001162 : Nat) := by decide +kernel
  have hInt3 : ((-44430737100 : Int)-1) * 167559761099017008001162 < (-6771009515383504000581 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6771009515383504000581 : Int) * 1099511627776 ≤ (-44430737100 : Int) * 167559761099017008001162 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082F01AtanRatio) = N3.frac (-44430737100) 1099511627776 := root129_rup_cert (-44430737100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F01AtanUp = N3.frac (-11107684275) (274877906944) := by simp only [q11EdgeS005G025082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-44430737100 : Int) * 274877906944 = (-11107684275 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082F01AtanRatio) = q11EdgeS005G025082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082F01AtanH0 : Rat := ((8942630384253921154813193193671929896254869221684408412763979438075843207781855891929686951487270194276214938700247899927853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G025082F01AtanH1 : Rat := ((2464650716526593055963338108048631378991003329574526098511040279852495046868845928019357629491794587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G025082F01AtanH2 : Rat := ((1222998684795537620821589313806075046756409380457934188896140698815352720093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G025082F01AtanH3 : Rat := ((144505144887073366376825896126109201333144523029935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G025082F01AtanH4 : Rat := ((13280417202166877320810127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G025082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F01AtanP1 : Rat := ((1974090399338177884201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G025082F01AtanP2 : Rat := ((3897032904759166629825020053760664965408401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G025082F01AtanP3 : Rat := ((7693095243190042593571891252445621616701568479282638904050572601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G025082F01AtanP4 : Rat := ((15186865460775667888670115795770199650055544668335253300632033508930269889908721376801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G025082F01AtanP5 : Rat := ((29980245302157819101006636793541312518959046089339397562077020223972669418241766366522144029822781865821001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G025082F01AtanP6 : Rat := ((59183714420793260594186714132776978593634238288909484885202292812008460591297750927663497653487745499608196543040696195971905201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G025082F01AtanH6_exact : hsum (-q11EdgeS005G025082F01AtanDown ^ 2) 6 0 = q11EdgeS005G025082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge8 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (-1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082F01AtanH5_exact : hsum (-q11EdgeS005G025082F01AtanDown ^ 2) 5 1 = q11EdgeS005G025082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge8 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (-1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1974090399338177884201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH6)) = q11EdgeS005G025082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F01AtanDown ^ 2) 5 0 q11EdgeS005G025082F01AtanH6 q11EdgeS005G025082F01AtanH5 q11EdgeS005G025082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ee2dc3667aec7f8 : q11EdgeS005G025082F01AtanH4 = N3.frac (13280417202166877320810127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanH4_exact : hsum (-q11EdgeS005G025082F01AtanDown ^ 2) 4 2 = q11EdgeS005G025082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge8 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (-1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F01AtanH4 = N3.frac (13280417202166877320810127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ee2dc3667aec7f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1974090399338177884201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1974090399338177884201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH5) = N3.frac (-1974090399338177884201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1974090399338177884201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280417202166877320810127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH5)) = N3.frac (13280417202166877320810127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280417202166877320810127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280417202166877320810127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH5)) = q11EdgeS005G025082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F01AtanDown ^ 2) 4 1 q11EdgeS005G025082F01AtanH5 q11EdgeS005G025082F01AtanH4 q11EdgeS005G025082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9685b4f240aa06cd : q11EdgeS005G025082F01AtanH3 = N3.frac (144505144887073366376825896126109201333144523029935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanH3_exact : hsum (-q11EdgeS005G025082F01AtanDown ^ 2) 3 3 = q11EdgeS005G025082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge8 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (-1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F01AtanH3 = N3.frac (144505144887073366376825896126109201333144523029935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9685b4f240aa06cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F01AtanH4 = N3.frac (13280417202166877320810127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ee2dc3667aec7f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1974090399338177884201 : Int) * (13280417202166877320810127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-26216744098003217905557473257545373256114103527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH4) = N3.frac (-26216744098003217905557473257545373256114103527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-26216744098003217905557473257545373256114103527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144505144887073366376825896126109201333144523029935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH4)) = N3.frac (144505144887073366376825896126109201333144523029935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144505144887073366376825896126109201333144523029935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144505144887073366376825896126109201333144523029935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH4)) = q11EdgeS005G025082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F01AtanDown ^ 2) 3 2 q11EdgeS005G025082F01AtanH4 q11EdgeS005G025082F01AtanH3 q11EdgeS005G025082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7431c1be652a491e : q11EdgeS005G025082F01AtanH2 = N3.frac (1222998684795537620821589313806075046756409380457934188896140698815352720093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanH2_exact : hsum (-q11EdgeS005G025082F01AtanDown ^ 2) 2 4 = q11EdgeS005G025082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge8 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (-1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F01AtanH2 = N3.frac (1222998684795537620821589313806075046756409380457934188896140698815352720093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7431c1be652a491e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F01AtanH3 = N3.frac (144505144887073366376825896126109201333144523029935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9685b4f240aa06cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1974090399338177884201 : Int) * (144505144887073366376825896126109201333144523029935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-285266219176543915927170841753496942407392015373949816426479736086556935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH3) = N3.frac (-285266219176543915927170841753496942407392015373949816426479736086556935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-285266219176543915927170841753496942407392015373949816426479736086556935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222998684795537620821589313806075046756409380457934188896140698815352720093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH3)) = N3.frac (1222998684795537620821589313806075046756409380457934188896140698815352720093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222998684795537620821589313806075046756409380457934188896140698815352720093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222998684795537620821589313806075046756409380457934188896140698815352720093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH3)) = q11EdgeS005G025082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F01AtanDown ^ 2) 2 3 q11EdgeS005G025082F01AtanH3 q11EdgeS005G025082F01AtanH2 q11EdgeS005G025082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bccfac8e06ea92c4 : q11EdgeS005G025082F01AtanH1 = N3.frac (2464650716526593055963338108048631378991003329574526098511040279852495046868845928019357629491794587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanH1_exact : hsum (-q11EdgeS005G025082F01AtanDown ^ 2) 1 5 = q11EdgeS005G025082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge8 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (-1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F01AtanH1 = N3.frac (2464650716526593055963338108048631378991003329574526098511040279852495046868845928019357629491794587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bccfac8e06ea92c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F01AtanH2 = N3.frac (1222998684795537620821589313806075046756409380457934188896140698815352720093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7431c1be652a491e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1974090399338177884201 : Int) * (1222998684795537620821589313806075046756409380457934188896140698815352720093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2414309962058089202911962577201313375120393747407850777792777182168736407793907257163580919950693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH2) = N3.frac (-2414309962058089202911962577201313375120393747407850777792777182168736407793907257163580919950693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2414309962058089202911962577201313375120393747407850777792777182168736407793907257163580919950693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464650716526593055963338108048631378991003329574526098511040279852495046868845928019357629491794587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH2)) = N3.frac (2464650716526593055963338108048631378991003329574526098511040279852495046868845928019357629491794587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464650716526593055963338108048631378991003329574526098511040279852495046868845928019357629491794587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464650716526593055963338108048631378991003329574526098511040279852495046868845928019357629491794587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH2)) = q11EdgeS005G025082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F01AtanDown ^ 2) 1 4 q11EdgeS005G025082F01AtanH2 q11EdgeS005G025082F01AtanH1 q11EdgeS005G025082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5341538525776a33 : q11EdgeS005G025082F01AtanH0 = N3.frac (8942630384253921154813193193671929896254869221684408412763979438075843207781855891929686951487270194276214938700247899927853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanH0_exact : hsum (-q11EdgeS005G025082F01AtanDown ^ 2) 0 6 = q11EdgeS005G025082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge8 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (-1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F01AtanH0 = N3.frac (8942630384253921154813193193671929896254869221684408412763979438075843207781855891929686951487270194276214938700247899927853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5341538525776a33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F01AtanH1 = N3.frac (2464650716526593055963338108048631378991003329574526098511040279852495046868845928019357629491794587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bccfac8e06ea92c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1974090399338177884201 : Int) * (2464650716526593055963338108048631378991003329574526098511040279852495046868845928019357629491794587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4865443317217108344566737318506248297561350468851059194255232337500802506498847462034197628407391649189552185322164619987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH1) = N3.frac (-4865443317217108344566737318506248297561350468851059194255232337500802506498847462034197628407391649189552185322164619987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4865443317217108344566737318506248297561350468851059194255232337500802506498847462034197628407391649189552185322164619987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942630384253921154813193193671929896254869221684408412763979438075843207781855891929686951487270194276214938700247899927853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH1)) = N3.frac (8942630384253921154813193193671929896254869221684408412763979438075843207781855891929686951487270194276214938700247899927853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942630384253921154813193193671929896254869221684408412763979438075843207781855891929686951487270194276214938700247899927853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942630384253921154813193193671929896254869221684408412763979438075843207781855891929686951487270194276214938700247899927853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F01AtanDown ^ 2)) * q11EdgeS005G025082F01AtanH1)) = q11EdgeS005G025082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F01AtanDown ^ 2) 0 5 q11EdgeS005G025082F01AtanH1 q11EdgeS005G025082F01AtanH0 q11EdgeS005G025082F01AtanH1_exact hBridge33
theorem q11EdgeS005G025082F01AtanP0_exact : (q11EdgeS005G025082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G025082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_faa4dd1b67410225 : q11EdgeS005G025082F01AtanP1 = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanP1_exact : (q11EdgeS005G025082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G025082F01AtanP1 = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_faa4dd1b67410225
  have hBridge2 : q11EdgeS005G025082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge10 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1974090399338177884201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F01AtanP0 * (q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1974090399338177884201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1974090399338177884201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F01AtanP0 * (q11EdgeS005G025082F01AtanDown ^ 2)) = q11EdgeS005G025082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01AtanDown ^ 2) 0 q11EdgeS005G025082F01AtanP0 q11EdgeS005G025082F01AtanP1 q11EdgeS005G025082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c55cf1ff16d8c01c : q11EdgeS005G025082F01AtanP2 = N3.frac (3897032904759166629825020053760664965408401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanP2_exact : (q11EdgeS005G025082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G025082F01AtanP2 = N3.frac (3897032904759166629825020053760664965408401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c55cf1ff16d8c01c
  have hBridge2 : q11EdgeS005G025082F01AtanP1 = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_faa4dd1b67410225
  have hBridge3 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge10 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1974090399338177884201 : Int) * (1974090399338177884201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3897032904759166629825020053760664965408401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F01AtanP1 * (q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (3897032904759166629825020053760664965408401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3897032904759166629825020053760664965408401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3897032904759166629825020053760664965408401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F01AtanP1 * (q11EdgeS005G025082F01AtanDown ^ 2)) = q11EdgeS005G025082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01AtanDown ^ 2) 1 q11EdgeS005G025082F01AtanP1 q11EdgeS005G025082F01AtanP2 q11EdgeS005G025082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e5937a41db1c9ae8 : q11EdgeS005G025082F01AtanP3 = N3.frac (7693095243190042593571891252445621616701568479282638904050572601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanP3_exact : (q11EdgeS005G025082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G025082F01AtanP3 = N3.frac (7693095243190042593571891252445621616701568479282638904050572601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5937a41db1c9ae8
  have hBridge2 : q11EdgeS005G025082F01AtanP2 = N3.frac (3897032904759166629825020053760664965408401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c55cf1ff16d8c01c
  have hBridge3 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge10 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3897032904759166629825020053760664965408401 : Int) * (1974090399338177884201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7693095243190042593571891252445621616701568479282638904050572601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F01AtanP2 * (q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (7693095243190042593571891252445621616701568479282638904050572601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7693095243190042593571891252445621616701568479282638904050572601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7693095243190042593571891252445621616701568479282638904050572601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F01AtanP2 * (q11EdgeS005G025082F01AtanDown ^ 2)) = q11EdgeS005G025082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01AtanDown ^ 2) 2 q11EdgeS005G025082F01AtanP2 q11EdgeS005G025082F01AtanP3 q11EdgeS005G025082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b39d258227937a64 : q11EdgeS005G025082F01AtanP4 = N3.frac (15186865460775667888670115795770199650055544668335253300632033508930269889908721376801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanP4_exact : (q11EdgeS005G025082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G025082F01AtanP4 = N3.frac (15186865460775667888670115795770199650055544668335253300632033508930269889908721376801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b39d258227937a64
  have hBridge2 : q11EdgeS005G025082F01AtanP3 = N3.frac (7693095243190042593571891252445621616701568479282638904050572601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5937a41db1c9ae8
  have hBridge3 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge10 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7693095243190042593571891252445621616701568479282638904050572601 : Int) * (1974090399338177884201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15186865460775667888670115795770199650055544668335253300632033508930269889908721376801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F01AtanP3 * (q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (15186865460775667888670115795770199650055544668335253300632033508930269889908721376801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15186865460775667888670115795770199650055544668335253300632033508930269889908721376801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15186865460775667888670115795770199650055544668335253300632033508930269889908721376801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F01AtanP3 * (q11EdgeS005G025082F01AtanDown ^ 2)) = q11EdgeS005G025082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01AtanDown ^ 2) 3 q11EdgeS005G025082F01AtanP3 q11EdgeS005G025082F01AtanP4 q11EdgeS005G025082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f5827b8eea064518 : q11EdgeS005G025082F01AtanP5 = N3.frac (29980245302157819101006636793541312518959046089339397562077020223972669418241766366522144029822781865821001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanP5_exact : (q11EdgeS005G025082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G025082F01AtanP5 = N3.frac (29980245302157819101006636793541312518959046089339397562077020223972669418241766366522144029822781865821001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5827b8eea064518
  have hBridge2 : q11EdgeS005G025082F01AtanP4 = N3.frac (15186865460775667888670115795770199650055544668335253300632033508930269889908721376801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b39d258227937a64
  have hBridge3 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge10 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15186865460775667888670115795770199650055544668335253300632033508930269889908721376801 : Int) * (1974090399338177884201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29980245302157819101006636793541312518959046089339397562077020223972669418241766366522144029822781865821001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F01AtanP4 * (q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (29980245302157819101006636793541312518959046089339397562077020223972669418241766366522144029822781865821001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29980245302157819101006636793541312518959046089339397562077020223972669418241766366522144029822781865821001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29980245302157819101006636793541312518959046089339397562077020223972669418241766366522144029822781865821001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F01AtanP4 * (q11EdgeS005G025082F01AtanDown ^ 2)) = q11EdgeS005G025082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01AtanDown ^ 2) 4 q11EdgeS005G025082F01AtanP4 q11EdgeS005G025082F01AtanP5 q11EdgeS005G025082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4fd5046c437dd5ee : q11EdgeS005G025082F01AtanP6 = N3.frac (59183714420793260594186714132776978593634238288909484885202292812008460591297750927663497653487745499608196543040696195971905201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanP6_exact : (q11EdgeS005G025082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G025082F01AtanP6 = N3.frac (59183714420793260594186714132776978593634238288909484885202292812008460591297750927663497653487745499608196543040696195971905201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4fd5046c437dd5ee
  have hBridge2 : q11EdgeS005G025082F01AtanP5 = N3.frac (29980245302157819101006636793541312518959046089339397562077020223972669418241766366522144029822781865821001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5827b8eea064518
  have hBridge3 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44430737101 : Int) * (-44430737101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1974090399338177884201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F01AtanDown ^ 2) = (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanDown) := pow_two q11EdgeS005G025082F01AtanDown
  have hBridge10 : (q11EdgeS005G025082F01AtanDown ^ 2) = N3.frac (1974090399338177884201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29980245302157819101006636793541312518959046089339397562077020223972669418241766366522144029822781865821001 : Int) * (1974090399338177884201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (59183714420793260594186714132776978593634238288909484885202292812008460591297750927663497653487745499608196543040696195971905201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F01AtanP5 * (q11EdgeS005G025082F01AtanDown ^ 2)) = N3.frac (59183714420793260594186714132776978593634238288909484885202292812008460591297750927663497653487745499608196543040696195971905201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59183714420793260594186714132776978593634238288909484885202292812008460591297750927663497653487745499608196543040696195971905201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (59183714420793260594186714132776978593634238288909484885202292812008460591297750927663497653487745499608196543040696195971905201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F01AtanP5 * (q11EdgeS005G025082F01AtanDown ^ 2)) = q11EdgeS005G025082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F01AtanDown ^ 2) 5 q11EdgeS005G025082F01AtanP5 q11EdgeS005G025082F01AtanP6 q11EdgeS005G025082F01AtanP5_exact hBridge19
def q11EdgeS005G025082F01AtanSeries : QI := ⟨((-6244415664896257121898302963068010422516020590550669819741640841198219084717697004149960599739533320846290466898248860903705097594107352925171724219349871669029 : Rat) / (45045 * 2 ^ 520)), ((-6244415664755637940226357024295296379423039308642870075700345069488975289517461410844728654125905329868197045274180653784607720043334946337935411895389883945179 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G025082F01AtanShifted : QI := ⟨((6240964543766740070087971805168016342507973259374018439809744890263523794703476507447993567052574892472617434232712658808327678281429019769201672150724277699891792382845225963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1248192908756030112059635345074302382355023705041290626872952980209090588699974979768802859642389476850618300596444604998771354094321521616887693749806636962290497960062595281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G025082F01AtanPositive : QI := ⟨((3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151 : Rat) / (859165191650390625 * 2 ^ 520)), ((16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G025082F01AtanValue : QI := ⟨((630864732787 : Rat) / 549755813888), ((157716183197 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_291ea7124fd399ee : q11EdgeS005G025082F01AtanSeries.lo = N3.frac (-6244415664896257121898302963068010422516020590550669819741640841198219084717697004149960599739533320846290466898248860903705097594107352925171724219349871669029) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4d4887ace1e9eca : q11EdgeS005G025082F01AtanSeries.hi = N3.frac (-6244415664755637940226357024295296379423039308642870075700345069488975289517461410844728654125905329868197045274180653784607720043334946337935411895389883945179) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanSeries_exact : atser q11EdgeS005G025082F01AtanRatio = q11EdgeS005G025082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082F01AtanRatio q11EdgeS005G025082F01AtanDown q11EdgeS005G025082F01AtanUp q11EdgeS005G025082F01AtanH0 q11EdgeS005G025082F01AtanP6 q11EdgeS005G025082F01AtanSeries
    q11EdgeS005G025082F01AtanDown_exact q11EdgeS005G025082F01AtanUp_exact q11EdgeS005G025082F01AtanH0_exact q11EdgeS005G025082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F01AtanDown = N3.frac (-44430737101) (1099511627776) := by simp only [q11EdgeS005G025082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F01AtanUp = N3.frac (-11107684275) (274877906944) := by simp only [q11EdgeS005G025082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F01AtanH0 = N3.frac (8942630384253921154813193193671929896254869221684408412763979438075843207781855891929686951487270194276214938700247899927853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5341538525776a33
  have hBridge7 : q11EdgeS005G025082F01AtanP6 = N3.frac (59183714420793260594186714132776978593634238288909484885202292812008460591297750927663497653487745499608196543040696195971905201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4fd5046c437dd5ee
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-44430737101 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-44430737101 : Int) * (8942630384253921154813193193671929896254869221684408412763979438075843207781855891929686951487270194276214938700247899927853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-397327659594200580857887307554360094063802298879796438578229063175717498863852156492195788518761042950039700918759545085221793510374153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanH0) = N3.frac (-397327659594200580857887307554360094063802298879796438578229063175717498863852156492195788518761042950039700918759545085221793510374153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G025082F01AtanDown) = N3.frac (44430737101) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-44430737101) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (44430737101 : Int) * (59183714420793260594186714132776978593634238288909484885202292812008460591297750927663497653487745499608196543040696195971905201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2629576056090927849332892944540455142958867553566925406919756237132769928319669379879595732436244416018287679108578203827238495167725562301 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G025082F01AtanDown) * q11EdgeS005G025082F01AtanP6) = N3.frac (2629576056090927849332892944540455142958867553566925406919756237132769928319669379879595732436244416018287679108578203827238495167725562301) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2629576056090927849332892944540455142958867553566925406919756237132769928319669379879595732436244416018287679108578203827238495167725562301 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2629576056090927849332892944540455142958867553566925406919756237132769928319669379879595732436244416018287679108578203827238495167725562301 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G025082F01AtanDown) * q11EdgeS005G025082F01AtanP6) / (13 : Rat)) = N3.frac (2629576056090927849332892944540455142958867553566925406919756237132769928319669379879595732436244416018287679108578203827238495167725562301) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-397327659594200580857887307554360094063802298879796438578229063175717498863852156492195788518761042950039700918759545085221793510374153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2629576056090927849332892944540455142958867553566925406919756237132769928319669379879595732436244416018287679108578203827238495167725562301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6244415664896257121898302963068010422516020590550669819741640841198219084717697004149960599739533320846290466898248860903705097594107352925171724219349871669029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanH0) - (((-q11EdgeS005G025082F01AtanDown) * q11EdgeS005G025082F01AtanP6) / (13 : Rat))) = N3.frac (-6244415664896257121898302963068010422516020590550669819741640841198219084717697004149960599739533320846290466898248860903705097594107352925171724219349871669029) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-397327659594200580857887307554360094063802298879796438578229063175717498863852156492195788518761042950039700918759545085221793510374153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2629576056090927849332892944540455142958867553566925406919756237132769928319669379879595732436244416018287679108578203827238495167725562301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6244415664896257103675340894357880426639072484885315679036688694979426014763786280819864996484224518280692041115075057896971481371660400402408952707011724923099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanH0) + (((-q11EdgeS005G025082F01AtanDown) * q11EdgeS005G025082F01AtanP6) / (13 : Rat))) = N3.frac (-6244415664896257103675340894357880426639072484885315679036688694979426014763786280819864996484224518280692041115075057896971481371660400402408952707011724923099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-11107684275 : Int) * 1099511627776 - (-44430737101 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G025082F01AtanUp - q11EdgeS005G025082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6244415664896257103675340894357880426639072484885315679036688694979426014763786280819864996484224518280692041115075057896971481371660400402408952707011724923099 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6244415664755637940226357024295296379423039308642870075700345069488975289517461410844728654125905329868197045274180653784607720043334946337935411895389883945179 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanH0) + (((-q11EdgeS005G025082F01AtanDown) * q11EdgeS005G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F01AtanUp - q11EdgeS005G025082F01AtanDown)) = N3.frac (-6244415664755637940226357024295296379423039308642870075700345069488975289517461410844728654125905329868197045274180653784607720043334946337935411895389883945179) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G025082F01AtanSeries.lo = N3.frac (-6244415664896257121898302963068010422516020590550669819741640841198219084717697004149960599739533320846290466898248860903705097594107352925171724219349871669029) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_291ea7124fd399ee
  have hBridge53 : q11EdgeS005G025082F01AtanSeries.hi = N3.frac (-6244415664755637940226357024295296379423039308642870075700345069488975289517461410844728654125905329868197045274180653784607720043334946337935411895389883945179) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4d4887ace1e9eca
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6244415664896257121898302963068010422516020590550669819741640841198219084717697004149960599739533320846290466898248860903705097594107352925171724219349871669029 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6244415664896257121898302963068010422516020590550669819741640841198219084717697004149960599739533320846290466898248860903705097594107352925171724219349871669029 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanH0) - (((-q11EdgeS005G025082F01AtanDown) * q11EdgeS005G025082F01AtanP6) / (13 : Rat))) = q11EdgeS005G025082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6244415664755637940226357024295296379423039308642870075700345069488975289517461410844728654125905329868197045274180653784607720043334946337935411895389883945179 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6244415664755637940226357024295296379423039308642870075700345069488975289517461410844728654125905329868197045274180653784607720043334946337935411895389883945179 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G025082F01AtanDown * q11EdgeS005G025082F01AtanH0) + (((-q11EdgeS005G025082F01AtanDown) * q11EdgeS005G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F01AtanUp - q11EdgeS005G025082F01AtanDown)) = q11EdgeS005G025082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_86bd2445ce272a53 : q11EdgeS005G025082F01AtanShifted.lo = N3.frac (6240964543766740070087971805168016342507973259374018439809744890263523794703476507447993567052574892472617434232712658808327678281429019769201672150724277699891792382845225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff2b39a7d4ca2ecc : q11EdgeS005G025082F01AtanShifted.hi = N3.frac (1248192908756030112059635345074302382355023705041290626872952980209090588699974979768802859642389476850618300596444604998771354094321521616887693749806636962290497960062595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanShifted_exact : atanS q11EdgeS005G025082F01AtanReduced = q11EdgeS005G025082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082F01AtanReduced q11EdgeS005G025082F01AtanRatio q11EdgeS005G025082F01AtanIndex q11EdgeS005G025082F01AtanSeries q11EdgeS005G025082F01AtanShifted
    q11EdgeS005G025082F01AtanIndex_exact q11EdgeS005G025082F01AtanRatio_exact q11EdgeS005G025082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F01AtanSeries.lo = N3.frac (-6244415664896257121898302963068010422516020590550669819741640841198219084717697004149960599739533320846290466898248860903705097594107352925171724219349871669029) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_291ea7124fd399ee
  have hBridge9 : q11EdgeS005G025082F01AtanSeries.hi = N3.frac (-6244415664755637940226357024295296379423039308642870075700345069488975289517461410844728654125905329868197045274180653784607720043334946337935411895389883945179) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4d4887ace1e9eca
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6244415664896257121898302963068010422516020590550669819741640841198219084717697004149960599739533320846290466898248860903705097594107352925171724219349871669029 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6240964543766740070087971805168016342507973259374018439809744890263523794703476507447993567052574892472617434232712658808327678281429019769201672150724277699891792382845225963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G025082F01AtanSeries.lo) = N3.frac (6240964543766740070087971805168016342507973259374018439809744890263523794703476507447993567052574892472617434232712658808327678281429019769201672150724277699891792382845225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6244415664755637940226357024295296379423039308642870075700345069488975289517461410844728654125905329868197045274180653784607720043334946337935411895389883945179 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1248192908756030112059635345074302382355023705041290626872952980209090588699974979768802859642389476850618300596444604998771354094321521616887693749806636962290497960062595281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G025082F01AtanSeries.hi) = N3.frac (1248192908756030112059635345074302382355023705041290626872952980209090588699974979768802859642389476850618300596444604998771354094321521616887693749806636962290497960062595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082F01AtanShifted.lo = N3.frac (6240964543766740070087971805168016342507973259374018439809744890263523794703476507447993567052574892472617434232712658808327678281429019769201672150724277699891792382845225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86bd2445ce272a53
  have hBridge21 : q11EdgeS005G025082F01AtanShifted.hi = N3.frac (1248192908756030112059635345074302382355023705041290626872952980209090588699974979768802859642389476850618300596444604998771354094321521616887693749806636962290497960062595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff2b39a7d4ca2ecc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6240964543766740070087971805168016342507973259374018439809744890263523794703476507447993567052574892472617434232712658808327678281429019769201672150724277699891792382845225963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6240964543766740070087971805168016342507973259374018439809744890263523794703476507447993567052574892472617434232712658808327678281429019769201672150724277699891792382845225963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G025082F01AtanSeries.lo) = q11EdgeS005G025082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1248192908756030112059635345074302382355023705041290626872952980209090588699974979768802859642389476850618300596444604998771354094321521616887693749806636962290497960062595281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1248192908756030112059635345074302382355023705041290626872952980209090588699974979768802859642389476850618300596444604998771354094321521616887693749806636962290497960062595281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G025082F01AtanSeries.hi) = q11EdgeS005G025082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f9c9ceebf8218b32 : q11EdgeS005G025082F01AtanPositive.lo = N3.frac (3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d884733cefed5530 : q11EdgeS005G025082F01AtanPositive.hi = N3.frac (16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F01AtanPositive_exact : atanP q11EdgeS005G025082F01AtanMagnitude = q11EdgeS005G025082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082F01AtanMagnitude q11EdgeS005G025082F01AtanReduced q11EdgeS005G025082F01AtanShifted q11EdgeS005G025082F01AtanPositive
    q11EdgeS005G025082F01AtanReduced_exact q11EdgeS005G025082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F01AtanMagnitude = N3.frac (68378106342683504000581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 30803548413650000000000 < (68378106342683504000581 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G025082F01AtanShifted.lo = N3.frac (6240964543766740070087971805168016342507973259374018439809744890263523794703476507447993567052574892472617434232712658808327678281429019769201672150724277699891792382845225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86bd2445ce272a53
  have hBridge24 : q11EdgeS005G025082F01AtanShifted.hi = N3.frac (1248192908756030112059635345074302382355023705041290626872952980209090588699974979768802859642389476850618300596444604998771354094321521616887693749806636962290497960062595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff2b39a7d4ca2ecc
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1248192908756030112059635345074302382355023705041290626872952980209090588699974979768802859642389476850618300596444604998771354094321521616887693749806636962290497960062595281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082F01AtanShifted.hi) = N3.frac (3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6240964543766740070087971805168016342507973259374018439809744890263523794703476507447993567052574892472617434232712658808327678281429019769201672150724277699891792382845225963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082F01AtanShifted.lo) = N3.frac (16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G025082F01AtanPositive.lo = N3.frac (3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9c9ceebf8218b32
  have hBridge46 : q11EdgeS005G025082F01AtanPositive.hi = N3.frac (16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d884733cefed5530
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082F01AtanShifted.hi) = q11EdgeS005G025082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082F01AtanShifted.lo) = q11EdgeS005G025082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G025082F01AtanValue_exact : atanI q11EdgeS005G025082F01AtanArgument = q11EdgeS005G025082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082F01AtanArgument q11EdgeS005G025082F01AtanMagnitude q11EdgeS005G025082F01AtanPositive q11EdgeS005G025082F01AtanValue
    q11EdgeS005G025082F01AtanMagnitude_exact q11EdgeS005G025082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F01AtanArgument = N3.frac (68378106342683504000581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 30803548413650000000000 ≤ (68378106342683504000581 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G025082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F01AtanPositive.lo = N3.frac (3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9c9ceebf8218b32
  have hBridge10 : q11EdgeS005G025082F01AtanPositive.hi = N3.frac (16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d884733cefed5530
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1261729465574 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1770326838387002303332195659051864819031054622973608497367863892728098481922346863620245674539150775250200402557309260127837854680372839408815982140401856954081172486331826176 rfl
  have hInt13 : (3384081686936069273934958380498777309030862857745094684704603485125432842136965350752918329897587993446717064603126013883274488997624897464533060645916351866406485986366607151 : Int) * 1099511627776 < ((1261729465574 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1178670760266631907362686938820119257200918196306588571477633300789708455258624442874092351637256279927033411173209607844365971741815311192927688364866981445918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G025082F01AtanPositive.lo) = N3.frac (1261729465574) 1099511627776 := root129_rdn_cert (1261729465574 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1261729465576 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8851636200024793432735480261502337177553936818988675867267756349890978161053674480251738805488417466316613935898147098399778228248673632521703917083905364605000089241839992831 rfl
  have hInt17 : (16920408434693756859958721762663722969688831619504707719983836756891098286202362574998557554076836741676417842419550611981332382521566047337207195488445370208636719111932507157 : Int) * 1099511627776 ≤ (1261729465576 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5893351793243377620738932727857583203605927277412309476959729617698056524851182052219951325393617809569555132754447241461240903862267120487014435442438827394999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G025082F01AtanPositive.hi) = N3.frac (1261729465576) 1099511627776 := root129_rup_cert (1261729465576 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G025082F01AtanValue.lo = N3.frac (630864732787) (549755813888) := by simp only [q11EdgeS005G025082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G025082F01AtanValue.hi = N3.frac (157716183197) (137438953472) := by simp only [q11EdgeS005G025082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1261729465574 : Int) * 549755813888 = (630864732787 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G025082F01AtanPositive.lo) = q11EdgeS005G025082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1261729465576 : Int) * 137438953472 = (157716183197 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G025082F01AtanPositive.hi) = q11EdgeS005G025082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G025082F01 : EV := ⟨⟨((53049683071 : Rat) / 274877906944), ((414450649 : Rat) / 2147483648)⟩, ⟨((1317870600137 : Rat) / 2199023255552), ((1317870600139 : Rat) / 2199023255552)⟩, ⟨((630864732787 : Rat) / 549755813888), ((157716183197 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G025082F01AtU_exact : edge q11EdgeS005G025082F01U q11EdgeS005G025082Y = q11EdgeS005G025082F01 := by
  refine q11Edge082_exact q11EdgeS005G025082F01U q11EdgeS005G025082Y q11EdgeS005G025082F01LogArgument q11EdgeS005G025082F01AtanArgument q11EdgeS005G025082F01LogValue q11EdgeS005G025082F01AtanValue q11EdgeS005G025082F01
    q11EdgeS005G025082F01LogArgument_exact q11EdgeS005G025082F01AtanArgument_exact q11EdgeS005G025082F01LogValue_exact q11EdgeS005G025082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F01U = N3.frac (68378106342683504000581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 41187662129710700845000 ≤ (68378106342683504000581 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G025082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082F01LogValue.lo = N3.frac (1317870600137) (1099511627776) := by simp only [q11EdgeS005G025082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082F01LogValue.hi = N3.frac (1317870600139) (1099511627776) := by simp only [q11EdgeS005G025082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1317870600137 : Int) * (2199023255552 : Int) = (1317870600137 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.lo) = N3.frac (1317870600137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1317870600139 : Int) * (2199023255552 : Int) = (1317870600139 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.hi) = N3.frac (1317870600139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082F01AtanValue.lo = N3.frac (630864732787) (549755813888) := by simp only [q11EdgeS005G025082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082F01AtanValue.hi = N3.frac (157716183197) (137438953472) := by simp only [q11EdgeS005G025082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1317870600137 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-881152655415 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.lo) - (1 : Rat)) = N3.frac (-881152655415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18114525373010449415220691468288000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (68378106342683504000581 : Int) * (-881152655415 : Int) * (18114525373010449415220691468288000 : Int) = (-12050309995220964701405744770559223 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.lo) - (1 : Rat))) = N3.frac (-12050309995220964701405744770559223) (18114525373010449415220691468288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (630864732787 : Int) * (35379932369161034014102913024 : Int) = (30363863029482382802097734375 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082F01AtanValue.lo) = N3.frac (30363863029482382802097734375) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18114525373010449415220691468288000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (18114525373010449415220691468288000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-12050309995220964701405744770559223 : Int) * 35379932369161034014102913024 + (30363863029482382802097734375 : Int) * 18114525373010449415220691468288000) * (18114525373010449415220691468288000 : Int) = (3495987875874015293268295229440777 : Int) * 18114525373010449415220691468288000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F01AtanValue.lo)) = N3.frac (3495987875874015293268295229440777) (18114525373010449415220691468288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1317870600139 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-881152655413 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.hi) - (1 : Rat)) = N3.frac (-881152655413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (68378106342683504000581 : Int) * (-881152655413 : Int) * (90572626865052247076103457341440000 : Int) = (-60251549975968067294343356844794953 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.hi) - (1 : Rat))) = N3.frac (-60251549975968067294343356844794953) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8844983092290258503525728256 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (157716183197 : Int) * (8844983092290258503525728256 : Int) = (7590965757382628336623515625 : Int) * 8237532425942140169 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082F01AtanValue.hi) = N3.frac (7590965757382628336623515625) (8844983092290258503525728256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8844983092290258503525728256 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-60251549975968067294343356844794953 : Int) * 8844983092290258503525728256 + (7590965757382628336623515625 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (17479939379630046872681443155205047 : Int) * 90572626865052247076103457341440000 * 8844983092290258503525728256 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F01AtanValue.hi)) = N3.frac (17479939379630046872681443155205047) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18114525373010449415220691468288000 : Nat) := by decide +kernel
  have hInt79 : (212198732284 : Int) * 18114525373010449415220691468288000 ≤ (3495987875874015293268295229440777 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3495987875874015293268295229440777 : Int) * 1099511627776 < ((212198732284 : Int)+1) * 18114525373010449415220691468288000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F01AtanValue.lo))) = N3.frac (212198732284) 1099511627776 := root129_rdn_cert (212198732284 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt83 : ((212198732288 : Int)-1) * 90572626865052247076103457341440000 < (17479939379630046872681443155205047 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (17479939379630046872681443155205047 : Int) * 1099511627776 ≤ (212198732288 : Int) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F01AtanValue.hi))) = N3.frac (212198732288) 1099511627776 := root129_rup_cert (212198732288 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082F01.g.lo = N3.frac (53049683071) (274877906944) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (212198732284 : Int) * 274877906944 = (53049683071 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F01AtanValue.lo))) = q11EdgeS005G025082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082F01.g.hi = N3.frac (414450649) (2147483648) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (212198732288 : Int) * 2147483648 = (414450649 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F01AtanValue.hi))) = q11EdgeS005G025082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082F01.l.lo = N3.frac (1317870600137) (2199023255552) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1317870600137 : Int) * 2199023255552 = (1317870600137 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.lo) = q11EdgeS005G025082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082F01.l.hi = N3.frac (1317870600139) (2199023255552) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1317870600139 : Int) * 2199023255552 = (1317870600139 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F01LogValue.hi) = q11EdgeS005G025082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082F01.a.lo = N3.frac (630864732787) (549755813888) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (630864732787 : Int) * 549755813888 = (630864732787 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082F01AtanValue.lo = q11EdgeS005G025082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082F01.a.hi = N3.frac (157716183197) (137438953472) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (157716183197 : Int) * 137438953472 = (157716183197 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082F01AtanValue.hi = q11EdgeS005G025082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082F01_exact : edge (q11EdgeS005G025082X + frequencyEdge 1) q11EdgeS005G025082Y = q11EdgeS005G025082F01 := by
  rw [q11EdgeS005G025082F01U_exact]
  exact q11EdgeS005G025082F01AtU_exact

end Li2Lean.P0.Q11Data
end
