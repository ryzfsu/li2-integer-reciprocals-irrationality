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

def q11EdgeS005G025082F03U : Rat := ((150753430602104905690581 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082F03LogArgument : Rat := ((23675455433175739299399848842323440276512117561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082F03AtanArgument : Rat := ((150753430602104905690581 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082F03U_exact : q11EdgeS005G025082X + frequencyEdge 3 = q11EdgeS005G025082F03U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 2 + (7 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (150753430602104905690581 : Int) * 41187662129710700845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X + frequencyEdge 3) = N3.frac (150753430602104905690581) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082F03U = N3.frac (150753430602104905690581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (150753430602104905690581 : Int) * 41187662129710700845000 = (150753430602104905690581 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X + frequencyEdge 3) = q11EdgeS005G025082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082F03LogArgument_exact : q11EdgeS005G025082F03U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082F03LogArgument := by
  have hBridge1 : q11EdgeS005G025082F03U = N3.frac (150753430602104905690581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150753430602104905690581 : Int) * (150753430602104905690581 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (22726596838303659867893526342323440276512117561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F03U * q11EdgeS005G025082F03U) = N3.frac (22726596838303659867893526342323440276512117561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03U ^ 2) = (q11EdgeS005G025082F03U * q11EdgeS005G025082F03U) := pow_two q11EdgeS005G025082F03U
  have hBridge8 : (q11EdgeS005G025082F03U ^ 2) = N3.frac (22726596838303659867893526342323440276512117561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22726596838303659867893526342323440276512117561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (23675455433175739299399848842323440276512117561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082F03U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (23675455433175739299399848842323440276512117561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082F03LogArgument = N3.frac (23675455433175739299399848842323440276512117561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23675455433175739299399848842323440276512117561 : Int) * 1696423511711205025198814693701083714025000000 = (23675455433175739299399848842323440276512117561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082F03U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082F03AtanArgument_exact : q11EdgeS005G025082F03U / q11EdgeS005G025082Y = q11EdgeS005G025082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G025082F03U = N3.frac (150753430602104905690581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150753430602104905690581 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (150753430602104905690581 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F03U / q11EdgeS005G025082Y) = N3.frac (150753430602104905690581) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082F03AtanArgument = N3.frac (150753430602104905690581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (150753430602104905690581 : Int) * 30803548413650000000000 = (150753430602104905690581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F03U / q11EdgeS005G025082Y) = q11EdgeS005G025082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082F03LogK : Int := 4
def q11EdgeS005G025082F03LogDown : Rat := ((959055859355 : Rat) / 1099511627776)
def q11EdgeS005G025082F03LogUp : Rat := ((239763964839 : Rat) / 274877906944)
def q11EdgeS005G025082F03LogY : Rat := ((-140455768421 : Rat) / 2058567487131)
theorem q11EdgeS005G025082F03LogK_exact : logRed q11EdgeS005G025082F03LogArgument = q11EdgeS005G025082F03LogK := by
  have hBridge1 : q11EdgeS005G025082F03LogArgument = N3.frac (23675455433175739299399848842323440276512117561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (18978017517676305710281773188114871155380041 : Int) * 23675455433175739299399848842323440276512117561 + (-264859102015478211999008548286405973053388185 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082F03LogArgument.num = (23675455433175739299399848842323440276512117561 : Int) ∧ q11EdgeS005G025082F03LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (18978017517676305710281773188114871155380041) (-264859102015478211999008548286405973053388185) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 23675455433175739299399848842323440276512117561 := by decide +kernel
  have hInt6 : (23675455433175739299399848842323440276512117561 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 23675455433175739299399848842323440276512117561 = 154 := N3.log2 hInt5 hInt6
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
  have hInt21 : (23675455433175739299399848842323440276512117561 : Int) * 1 * (27142776187379280403181035099217339424400000000 : Int) = (23675455433175739299399848842323440276512117561 : Int) * 1696423511711205025198814693701083714025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F03LogArgument / pow2z (4 : Int)) = N3.frac (23675455433175739299399848842323440276512117561) (27142776187379280403181035099217339424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27142776187379280403181035099217339424400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (23675455433175739299399848842323440276512117561 : Int) * 3 ≤ (4 : Int) * 27142776187379280403181035099217339424400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G025082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (27142776187379280403181035099217339424400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 27142776187379280403181035099217339424400000000 ≤ (23675455433175739299399848842323440276512117561 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (154 : Int) - 150 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23675455433175739299399848842323440276512117561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G025082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G025082F03LogDown_exact : rdn (q11EdgeS005G025082F03LogArgument / pow2z q11EdgeS005G025082F03LogK) = q11EdgeS005G025082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F03LogArgument = N3.frac (23675455433175739299399848842323440276512117561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27142776187379280403181035099217339424400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23675455433175739299399848842323440276512117561 : Int) * 1 * (27142776187379280403181035099217339424400000000 : Int) = (23675455433175739299399848842323440276512117561 : Int) * 1696423511711205025198814693701083714025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F03LogArgument / pow2z q11EdgeS005G025082F03LogK) = N3.frac (23675455433175739299399848842323440276512117561) (27142776187379280403181035099217339424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27142776187379280403181035099217339424400000000 : Nat) := by decide +kernel
  have hInt17 : (959055859355 : Int) * 27142776187379280403181035099217339424400000000 ≤ (23675455433175739299399848842323440276512117561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23675455433175739299399848842323440276512117561 : Int) * 1099511627776 < ((959055859355 : Int)+1) * 27142776187379280403181035099217339424400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082F03LogArgument / pow2z q11EdgeS005G025082F03LogK)) = N3.frac (959055859355) 1099511627776 := root129_rdn_cert (959055859355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F03LogDown = N3.frac (959055859355) (1099511627776) := by simp only [q11EdgeS005G025082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (959055859355 : Int) * 1099511627776 = (959055859355 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082F03LogArgument / pow2z q11EdgeS005G025082F03LogK)) = q11EdgeS005G025082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F03LogUp_exact : rup (q11EdgeS005G025082F03LogArgument / pow2z q11EdgeS005G025082F03LogK) = q11EdgeS005G025082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F03LogArgument = N3.frac (23675455433175739299399848842323440276512117561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27142776187379280403181035099217339424400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23675455433175739299399848842323440276512117561 : Int) * 1 * (27142776187379280403181035099217339424400000000 : Int) = (23675455433175739299399848842323440276512117561 : Int) * 1696423511711205025198814693701083714025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F03LogArgument / pow2z q11EdgeS005G025082F03LogK) = N3.frac (23675455433175739299399848842323440276512117561) (27142776187379280403181035099217339424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27142776187379280403181035099217339424400000000 : Nat) := by decide +kernel
  have hInt17 : ((959055859356 : Int)-1) * 27142776187379280403181035099217339424400000000 < (23675455433175739299399848842323440276512117561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23675455433175739299399848842323440276512117561 : Int) * 1099511627776 ≤ (959055859356 : Int) * 27142776187379280403181035099217339424400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082F03LogArgument / pow2z q11EdgeS005G025082F03LogK)) = N3.frac (959055859356) 1099511627776 := root129_rup_cert (959055859356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F03LogUp = N3.frac (239763964839) (274877906944) := by simp only [q11EdgeS005G025082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (959055859356 : Int) * 274877906944 = (239763964839 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082F03LogArgument / pow2z q11EdgeS005G025082F03LogK)) = q11EdgeS005G025082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F03LogY_exact : logCoordinate q11EdgeS005G025082F03LogDown = q11EdgeS005G025082F03LogY := by
  have hBridge1 : q11EdgeS005G025082F03LogDown = N3.frac (959055859355) (1099511627776) := by simp only [q11EdgeS005G025082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((959055859355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-140455768421 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082F03LogDown - (1 : Rat)) = N3.frac (-140455768421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((959055859355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2058567487131 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F03LogDown + (1 : Rat)) = N3.frac (2058567487131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-140455768421 : Int) * 1099511627776 * (2058567487131 : Int) = (-140455768421 : Int) * 1099511627776 * (2058567487131 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082F03LogDown - (1 : Rat)) / (q11EdgeS005G025082F03LogDown + (1 : Rat))) = N3.frac (-140455768421) (2058567487131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082F03LogDown = ((q11EdgeS005G025082F03LogDown - (1 : Rat)) / (q11EdgeS005G025082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082F03LogDown = N3.frac (-140455768421) (2058567487131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-140455768421 : Int) * 2058567487131 = (-140455768421 : Int) * 2058567487131 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082F03LogDown = q11EdgeS005G025082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082F03LogH0 : Rat := ((175657159909914950726469443647847942074650559915436370066590993495071049079459802473758657829061401189711723342958888045302244 : Rat) / 175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795)
def q11EdgeS005G025082F03LogH1 : Rat := ((13834214545151849252283374998890044352722776233565494273920924792453029853829778992002197603712156089 : Rat) / 41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595)
def q11EdgeS005G025082F03LogH2 : Rat := ((1959778948303130234912883603302943090042935047141220842324750227281343640864 : Rat) / 9766301567344553533890361735729064737784967816372723601069304708840830339395)
def q11EdgeS005G025082F03LogH3 : Rat := ((66085699095817055843447112478120490476070247169517 : Rat) / 460924621328503554922634036775671312455300589376639)
def q11EdgeS005G025082F03LogH4 : Rat := ((1733046351694290392008220 : Rat) / 15538233696600412785574257)
def q11EdgeS005G025082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F03LogP1 : Rat := ((19727822882733580833241 : Rat) / 4237700099072839850611161)
def q11EdgeS005G025082F03LogP2 : Rat := ((389186995692506691420154992880022559850564081 : Rat) / 17958102129681956685297430004246934251505217767921)
def q11EdgeS005G025082F03LogP3 : Rat := ((7677812119284969063523317281037021502194465949557156032983845416521 : Rat) / 76101051174113404160184636901784920034688060906800443644695880848110366281)
def q11EdgeS005G025082F03LogP4 : Rat := ((151466517616159221981970325888134520030373551375592170395638193142024344033665813887374561 : Rat) / 322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241)
def q11EdgeS005G025082F03LogP5 : Rat := ((2988104632196034926572206273568597231693244716393986829877709365768991248385482531698224250107741461788246582201 : Rat) / 1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801)
def q11EdgeS005G025082F03LogP6 : Rat := ((58948798939039148020000019886021701594156027872699950302031337679266883226630114088158177751613826515360408928566407012953379979743441 : Rat) / 5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961)
theorem q11EdgeS005G025082F03LogH6_exact : hsum (q11EdgeS005G025082F03LogY ^ 2) 6 0 = q11EdgeS005G025082F03LogH6 := by
  have hBridge1 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge8 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082F03LogH5_exact : hsum (q11EdgeS005G025082F03LogY ^ 2) 5 1 = q11EdgeS005G025082F03LogH5 := by
  have hBridge1 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge8 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19727822882733580833241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4237700099072839850611161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH6)) = q11EdgeS005G025082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 5 0 q11EdgeS005G025082F03LogH6 q11EdgeS005G025082F03LogH5 q11EdgeS005G025082F03LogH6_exact hBridge32
theorem q11EdgeS005G025082F03LogH4_exact : hsum (q11EdgeS005G025082F03LogY ^ 2) 4 2 = q11EdgeS005G025082F03LogH4 := by
  have hBridge1 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge8 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F03LogH4 = N3.frac (1733046351694290392008220) (15538233696600412785574257) := by simp only [q11EdgeS005G025082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46614701089801238356722771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19727822882733580833241 : Int) * (1 : Int) * (46614701089801238356722771 : Int) = (19727822882733580833241 : Int) * 4237700099072839850611161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH5) = N3.frac (19727822882733580833241) (46614701089801238356722771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46614701089801238356722771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15538233696600412785574257 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46614701089801238356722771 + (19727822882733580833241 : Int) * 9) * (15538233696600412785574257 : Int) = (1733046351694290392008220 : Int) * 9 * 46614701089801238356722771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH5)) = N3.frac (1733046351694290392008220) (15538233696600412785574257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15538233696600412785574257 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15538233696600412785574257 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1733046351694290392008220 : Int) * 15538233696600412785574257 = (1733046351694290392008220 : Int) * 15538233696600412785574257 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH5)) = q11EdgeS005G025082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 4 1 q11EdgeS005G025082F03LogH5 q11EdgeS005G025082F03LogH4 q11EdgeS005G025082F03LogH5_exact hBridge32
theorem q11EdgeS005G025082F03LogH3_exact : hsum (q11EdgeS005G025082F03LogY ^ 2) 3 3 = q11EdgeS005G025082F03LogH3 := by
  have hBridge1 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge8 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F03LogH3 = N3.frac (66085699095817055843447112478120490476070247169517) (460924621328503554922634036775671312455300589376639) := by simp only [q11EdgeS005G025082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F03LogH4 = N3.frac (1733046351694290392008220) (15538233696600412785574257) := by simp only [q11EdgeS005G025082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15538233696600412785574257 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65846374475500507846090576682238758922185798482377 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19727822882733580833241 : Int) * (1733046351694290392008220 : Int) * (65846374475500507846090576682238758922185798482377 : Int) = (34189231473792571050933685125961650554921241020 : Int) * 4237700099072839850611161 * 15538233696600412785574257 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH4) = N3.frac (34189231473792571050933685125961650554921241020) (65846374475500507846090576682238758922185798482377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65846374475500507846090576682238758922185798482377 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (460924621328503554922634036775671312455300589376639 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65846374475500507846090576682238758922185798482377 + (34189231473792571050933685125961650554921241020 : Int) * 7) * (460924621328503554922634036775671312455300589376639 : Int) = (66085699095817055843447112478120490476070247169517 : Int) * 7 * 65846374475500507846090576682238758922185798482377 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH4)) = N3.frac (66085699095817055843447112478120490476070247169517) (460924621328503554922634036775671312455300589376639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (460924621328503554922634036775671312455300589376639 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (460924621328503554922634036775671312455300589376639 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66085699095817055843447112478120490476070247169517 : Int) * 460924621328503554922634036775671312455300589376639 = (66085699095817055843447112478120490476070247169517 : Int) * 460924621328503554922634036775671312455300589376639 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH4)) = q11EdgeS005G025082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 3 2 q11EdgeS005G025082F03LogH4 q11EdgeS005G025082F03LogH3 q11EdgeS005G025082F03LogH4_exact hBridge32
theorem q11EdgeS005G025082F03LogH2_exact : hsum (q11EdgeS005G025082F03LogY ^ 2) 2 4 = q11EdgeS005G025082F03LogH2 := by
  have hBridge1 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge8 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F03LogH2 = N3.frac (1959778948303130234912883603302943090042935047141220842324750227281343640864) (9766301567344553533890361735729064737784967816372723601069304708840830339395) := by simp only [q11EdgeS005G025082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F03LogH3 = N3.frac (66085699095817055843447112478120490476070247169517) (460924621328503554922634036775671312455300589376639) := by simp only [q11EdgeS005G025082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (460924621328503554922634036775671312455300589376639 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1953260313468910706778072347145812947556993563274544720213860941768166067879 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19727822882733580833241 : Int) * (66085699095817055843447112478120490476070247169517 : Int) * (1953260313468910706778072347145812947556993563274544720213860941768166067879 : Int) = (1303726966843905626962251231426028497188296773335224422177857102635514597 : Int) * 4237700099072839850611161 * 460924621328503554922634036775671312455300589376639 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH3) = N3.frac (1303726966843905626962251231426028497188296773335224422177857102635514597) (1953260313468910706778072347145812947556993563274544720213860941768166067879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1953260313468910706778072347145812947556993563274544720213860941768166067879 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9766301567344553533890361735729064737784967816372723601069304708840830339395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1953260313468910706778072347145812947556993563274544720213860941768166067879 + (1303726966843905626962251231426028497188296773335224422177857102635514597 : Int) * 5) * (9766301567344553533890361735729064737784967816372723601069304708840830339395 : Int) = (1959778948303130234912883603302943090042935047141220842324750227281343640864 : Int) * 5 * 1953260313468910706778072347145812947556993563274544720213860941768166067879 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH3)) = N3.frac (1959778948303130234912883603302943090042935047141220842324750227281343640864) (9766301567344553533890361735729064737784967816372723601069304708840830339395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9766301567344553533890361735729064737784967816372723601069304708840830339395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9766301567344553533890361735729064737784967816372723601069304708840830339395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1959778948303130234912883603302943090042935047141220842324750227281343640864 : Int) * 9766301567344553533890361735729064737784967816372723601069304708840830339395 = (1959778948303130234912883603302943090042935047141220842324750227281343640864 : Int) * 9766301567344553533890361735729064737784967816372723601069304708840830339395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH3)) = q11EdgeS005G025082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 2 3 q11EdgeS005G025082F03LogH3 q11EdgeS005G025082F03LogH2 q11EdgeS005G025082F03LogH3_exact hBridge32
theorem q11EdgeS005G025082F03LogH1_exact : hsum (q11EdgeS005G025082F03LogY ^ 2) 1 5 = q11EdgeS005G025082F03LogH1 := by
  have hBridge1 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge8 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F03LogH1 = N3.frac (13834214545151849252283374998890044352722776233565494273920924792453029853829778992002197603712156089) (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595) := by simp only [q11EdgeS005G025082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F03LogH2 = N3.frac (1959778948303130234912883603302943090042935047141220842324750227281343640864) (9766301567344553533890361735729064737784967816372723601069304708840830339395) := by simp only [q11EdgeS005G025082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9766301567344553533890361735729064737784967816372723601069304708840830339395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19727822882733580833241 : Int) * (1959778948303130234912883603302943090042935047141220842324750227281343640864 : Int) * (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 : Int) = (38662171981434043994404801366618344692449819877173624800976620009206177881188261648247069777160224 : Int) * 4237700099072839850611161 * 9766301567344553533890361735729064737784967816372723601069304708840830339395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH2) = N3.frac (38662171981434043994404801366618344692449819877173624800976620009206177881188261648247069777160224) (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 + (38662171981434043994404801366618344692449819877173624800976620009206177881188261648247069777160224 : Int) * 3) * (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 : Int) = (13834214545151849252283374998890044352722776233565494273920924792453029853829778992002197603712156089 : Int) * 3 * 41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH2)) = N3.frac (13834214545151849252283374998890044352722776233565494273920924792453029853829778992002197603712156089) (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13834214545151849252283374998890044352722776233565494273920924792453029853829778992002197603712156089 : Int) * 41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 = (13834214545151849252283374998890044352722776233565494273920924792453029853829778992002197603712156089 : Int) * 41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH2)) = q11EdgeS005G025082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 1 4 q11EdgeS005G025082F03LogH2 q11EdgeS005G025082F03LogH1 q11EdgeS005G025082F03LogH2_exact hBridge32
theorem q11EdgeS005G025082F03LogH0_exact : hsum (q11EdgeS005G025082F03LogY ^ 2) 0 6 = q11EdgeS005G025082F03LogH0 := by
  have hBridge1 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge8 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F03LogH0 = N3.frac (175657159909914950726469443647847942074650559915436370066590993495071049079459802473758657829061401189711723342958888045302244) (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795) := by simp only [q11EdgeS005G025082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F03LogH1 = N3.frac (13834214545151849252283374998890044352722776233565494273920924792453029853829778992002197603712156089) (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595) := by simp only [q11EdgeS005G025082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19727822882733580833241 : Int) * (13834214545151849252283374998890044352722776233565494273920924792453029853829778992002197603712156089 : Int) * (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 : Int) = (272918934268492388477077811442651802637176690169508955079194962900964909566005217959951346588730090227164125476489271754449 : Int) * 4237700099072839850611161 * 41386657119511245624866910592570278024090979241064961947359844517331471027845772191061851601804987595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH1) = N3.frac (272918934268492388477077811442651802637176690169508955079194962900964909566005217959951346588730090227164125476489271754449) (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 + (272918934268492388477077811442651802637176690169508955079194962900964909566005217959951346588730090227164125476489271754449 : Int) * 1) * (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 : Int) = (175657159909914950726469443647847942074650559915436370066590993495071049079459802473758657829061401189711723342958888045302244 : Int) * 1 * 175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH1)) = N3.frac (175657159909914950726469443647847942074650559915436370066590993495071049079459802473758657829061401189711723342958888045302244) (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (175657159909914950726469443647847942074650559915436370066590993495071049079459802473758657829061401189711723342958888045302244 : Int) * 175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 = (175657159909914950726469443647847942074650559915436370066590993495071049079459802473758657829061401189711723342958888045302244 : Int) * 175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F03LogY ^ 2) * q11EdgeS005G025082F03LogH1)) = q11EdgeS005G025082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 0 5 q11EdgeS005G025082F03LogH1 q11EdgeS005G025082F03LogH0 q11EdgeS005G025082F03LogH1_exact hBridge32
theorem q11EdgeS005G025082F03LogP0_exact : (q11EdgeS005G025082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F03LogP0 := by
  have hBridge1 : q11EdgeS005G025082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082F03LogP1_exact : (q11EdgeS005G025082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F03LogP1 := by
  have hBridge1 : q11EdgeS005G025082F03LogP1 = N3.frac (19727822882733580833241) (4237700099072839850611161) := by simp only [q11EdgeS005G025082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge10 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (19727822882733580833241 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 1 * 4237700099072839850611161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F03LogP0 * (q11EdgeS005G025082F03LogY ^ 2)) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19727822882733580833241 : Int) * 4237700099072839850611161 = (19727822882733580833241 : Int) * 4237700099072839850611161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F03LogP0 * (q11EdgeS005G025082F03LogY ^ 2)) = q11EdgeS005G025082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 0 q11EdgeS005G025082F03LogP0 q11EdgeS005G025082F03LogP1 q11EdgeS005G025082F03LogP0_exact hBridge19
theorem q11EdgeS005G025082F03LogP2_exact : (q11EdgeS005G025082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F03LogP2 := by
  have hBridge1 : q11EdgeS005G025082F03LogP2 = N3.frac (389186995692506691420154992880022559850564081) (17958102129681956685297430004246934251505217767921) := by simp only [q11EdgeS005G025082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F03LogP1 = N3.frac (19727822882733580833241) (4237700099072839850611161) := by simp only [q11EdgeS005G025082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge10 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge9.trans hBridge8
  have hInt11 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17958102129681956685297430004246934251505217767921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19727822882733580833241 : Int) * (19727822882733580833241 : Int) * (17958102129681956685297430004246934251505217767921 : Int) = (389186995692506691420154992880022559850564081 : Int) * 4237700099072839850611161 * 4237700099072839850611161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F03LogP1 * (q11EdgeS005G025082F03LogY ^ 2)) = N3.frac (389186995692506691420154992880022559850564081) (17958102129681956685297430004246934251505217767921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17958102129681956685297430004246934251505217767921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17958102129681956685297430004246934251505217767921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (389186995692506691420154992880022559850564081 : Int) * 17958102129681956685297430004246934251505217767921 = (389186995692506691420154992880022559850564081 : Int) * 17958102129681956685297430004246934251505217767921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F03LogP1 * (q11EdgeS005G025082F03LogY ^ 2)) = q11EdgeS005G025082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 1 q11EdgeS005G025082F03LogP1 q11EdgeS005G025082F03LogP2 q11EdgeS005G025082F03LogP1_exact hBridge19
theorem q11EdgeS005G025082F03LogP3_exact : (q11EdgeS005G025082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F03LogP3 := by
  have hBridge1 : q11EdgeS005G025082F03LogP3 = N3.frac (7677812119284969063523317281037021502194465949557156032983845416521) (76101051174113404160184636901784920034688060906800443644695880848110366281) := by simp only [q11EdgeS005G025082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F03LogP2 = N3.frac (389186995692506691420154992880022559850564081) (17958102129681956685297430004246934251505217767921) := by simp only [q11EdgeS005G025082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge10 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge9.trans hBridge8
  have hInt11 : (17958102129681956685297430004246934251505217767921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76101051174113404160184636901784920034688060906800443644695880848110366281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (389186995692506691420154992880022559850564081 : Int) * (19727822882733580833241 : Int) * (76101051174113404160184636901784920034688060906800443644695880848110366281 : Int) = (7677812119284969063523317281037021502194465949557156032983845416521 : Int) * 17958102129681956685297430004246934251505217767921 * 4237700099072839850611161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F03LogP2 * (q11EdgeS005G025082F03LogY ^ 2)) = N3.frac (7677812119284969063523317281037021502194465949557156032983845416521) (76101051174113404160184636901784920034688060906800443644695880848110366281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76101051174113404160184636901784920034688060906800443644695880848110366281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76101051174113404160184636901784920034688060906800443644695880848110366281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7677812119284969063523317281037021502194465949557156032983845416521 : Int) * 76101051174113404160184636901784920034688060906800443644695880848110366281 = (7677812119284969063523317281037021502194465949557156032983845416521 : Int) * 76101051174113404160184636901784920034688060906800443644695880848110366281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F03LogP2 * (q11EdgeS005G025082F03LogY ^ 2)) = q11EdgeS005G025082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 2 q11EdgeS005G025082F03LogP2 q11EdgeS005G025082F03LogP3 q11EdgeS005G025082F03LogP2_exact hBridge19
theorem q11EdgeS005G025082F03LogP4_exact : (q11EdgeS005G025082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F03LogP4 := by
  have hBridge1 : q11EdgeS005G025082F03LogP4 = N3.frac (151466517616159221981970325888134520030373551375592170395638193142024344033665813887374561) (322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241) := by simp only [q11EdgeS005G025082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F03LogP3 = N3.frac (7677812119284969063523317281037021502194465949557156032983845416521) (76101051174113404160184636901784920034688060906800443644695880848110366281) := by simp only [q11EdgeS005G025082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge10 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge9.trans hBridge8
  have hInt11 : (76101051174113404160184636901784920034688060906800443644695880848110366281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7677812119284969063523317281037021502194465949557156032983845416521 : Int) * (19727822882733580833241 : Int) * (322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241 : Int) = (151466517616159221981970325888134520030373551375592170395638193142024344033665813887374561 : Int) * 76101051174113404160184636901784920034688060906800443644695880848110366281 * 4237700099072839850611161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F03LogP3 * (q11EdgeS005G025082F03LogY ^ 2)) = N3.frac (151466517616159221981970325888134520030373551375592170395638193142024344033665813887374561) (322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (151466517616159221981970325888134520030373551375592170395638193142024344033665813887374561 : Int) * 322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241 = (151466517616159221981970325888134520030373551375592170395638193142024344033665813887374561 : Int) * 322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F03LogP3 * (q11EdgeS005G025082F03LogY ^ 2)) = q11EdgeS005G025082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 3 q11EdgeS005G025082F03LogP3 q11EdgeS005G025082F03LogP4 q11EdgeS005G025082F03LogP3_exact hBridge19
theorem q11EdgeS005G025082F03LogP5_exact : (q11EdgeS005G025082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F03LogP5 := by
  have hBridge1 : q11EdgeS005G025082F03LogP5 = N3.frac (2988104632196034926572206273568597231693244716393986829877709365768991248385482531698224250107741461788246582201) (1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801) := by simp only [q11EdgeS005G025082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F03LogP4 = N3.frac (151466517616159221981970325888134520030373551375592170395638193142024344033665813887374561) (322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241) := by simp only [q11EdgeS005G025082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge10 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge9.trans hBridge8
  have hInt11 : (322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (151466517616159221981970325888134520030373551375592170395638193142024344033665813887374561 : Int) * (19727822882733580833241 : Int) * (1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801 : Int) = (2988104632196034926572206273568597231693244716393986829877709365768991248385482531698224250107741461788246582201 : Int) * 322493432100087628245716186435612556031877760319986716472933853381803670346850172917365077416662241 * 4237700099072839850611161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F03LogP4 * (q11EdgeS005G025082F03LogY ^ 2)) = N3.frac (2988104632196034926572206273568597231693244716393986829877709365768991248385482531698224250107741461788246582201) (1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2988104632196034926572206273568597231693244716393986829877709365768991248385482531698224250107741461788246582201 : Int) * 1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801 = (2988104632196034926572206273568597231693244716393986829877709365768991248385482531698224250107741461788246582201 : Int) * 1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F03LogP4 * (q11EdgeS005G025082F03LogY ^ 2)) = q11EdgeS005G025082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 4 q11EdgeS005G025082F03LogP4 q11EdgeS005G025082F03LogP5 q11EdgeS005G025082F03LogP4_exact hBridge19
theorem q11EdgeS005G025082F03LogP6_exact : (q11EdgeS005G025082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F03LogP6 := by
  have hBridge1 : q11EdgeS005G025082F03LogP6 = N3.frac (58948798939039148020000019886021701594156027872699950302031337679266883226630114088158177751613826515360408928566407012953379979743441) (5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961) := by simp only [q11EdgeS005G025082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F03LogP5 = N3.frac (2988104632196034926572206273568597231693244716393986829877709365768991248385482531698224250107741461788246582201) (1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801) := by simp only [q11EdgeS005G025082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge10 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge9.trans hBridge8
  have hInt11 : (1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2988104632196034926572206273568597231693244716393986829877709365768991248385482531698224250107741461788246582201 : Int) * (19727822882733580833241 : Int) * (5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961 : Int) = (58948798939039148020000019886021701594156027872699950302031337679266883226630114088158177751613826515360408928566407012953379979743441 : Int) * 1366630449160881493542797655868093170950753635521559956713078949601325331193977640954275634928358476099879682214148561871801 * 4237700099072839850611161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F03LogP5 * (q11EdgeS005G025082F03LogY ^ 2)) = N3.frac (58948798939039148020000019886021701594156027872699950302031337679266883226630114088158177751613826515360408928566407012953379979743441) (5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58948798939039148020000019886021701594156027872699950302031337679266883226630114088158177751613826515360408928566407012953379979743441 : Int) * 5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961 = (58948798939039148020000019886021701594156027872699950302031337679266883226630114088158177751613826515360408928566407012953379979743441 : Int) * 5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F03LogP5 * (q11EdgeS005G025082F03LogY ^ 2)) = q11EdgeS005G025082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03LogY ^ 2) 5 q11EdgeS005G025082F03LogP5 q11EdgeS005G025082F03LogP6 q11EdgeS005G025082F03LogP5_exact hBridge19
def q11EdgeS005G025082F03LogPositive : QI := ⟨((2898221014745 : Rat) / 1099511627776), ((2898221014747 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082F03LogPositive_exact : logPos q11EdgeS005G025082F03LogArgument q11EdgeS005G025082F03LogK = q11EdgeS005G025082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082F03LogArgument q11EdgeS005G025082F03LogK q11EdgeS005G025082F03LogDown q11EdgeS005G025082F03LogUp q11EdgeS005G025082F03LogY q11EdgeS005G025082F03LogH0 q11EdgeS005G025082F03LogP6 q11EdgeS005G025082F03LogPositive
    q11EdgeS005G025082F03LogDown_exact q11EdgeS005G025082F03LogUp_exact q11EdgeS005G025082F03LogY_exact q11EdgeS005G025082F03LogH0_exact q11EdgeS005G025082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F03LogDown = N3.frac (959055859355) (1099511627776) := by simp only [q11EdgeS005G025082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F03LogUp = N3.frac (239763964839) (274877906944) := by simp only [q11EdgeS005G025082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F03LogY = N3.frac (-140455768421) (2058567487131) := by simp only [q11EdgeS005G025082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082F03LogH0 = N3.frac (175657159909914950726469443647847942074650559915436370066590993495071049079459802473758657829061401189711723342958888045302244) (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795) := by simp only [q11EdgeS005G025082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F03LogP6 = N3.frac (58948798939039148020000019886021701594156027872699950302031337679266883226630114088158177751613826515360408928566407012953379979743441) (5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961) := by simp only [q11EdgeS005G025082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (959055859355 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2058567487131 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-140455768421 : Int) * 1 < (0 : Int) * 2058567487131 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082F03LogY) = N3.frac (140455768421) (2058567487131) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140455768421) (2058567487131))
  have hInt18 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-140455768421 : Int) * (175657159909914950726469443647847942074650559915436370066590993495071049079459802473758657829061401189711723342958888045302244 : Int) * (361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 : Int) = (-24672061373797579541042617891934840027058541337980516137233960931268016674446131244032648973482426769291923701607453540214637340215636724 : Int) * 2058567487131 * 175384240975646458337992365836405290272013383225266861111511798532170084169893797255798706482472671099484559217482398773547795 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0) = N3.frac (-24672061373797579541042617891934840027058541337980516137233960931268016674446131244032648973482426769291923701607453540214637340215636724) (361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-24672061373797579541042617891934840027058541337980516137233960931268016674446131244032648973482426769291923701607453540214637340215636724 : Int) * (361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 : Int) = (-49344122747595159082085235783869680054117082675961032274467921862536033348892262488065297946964853538583847403214907080429274680431273448 : Int) * 1 * 361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) = N3.frac (-49344122747595159082085235783869680054117082675961032274467921862536033348892262488065297946964853538583847403214907080429274680431273448) (361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11921925966958819787370080823406951326192832717549566987834373880524470032065338568379002415858120994774425898330450628180696606017982353241569663378244957002891 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (140455768421 : Int) * (58948798939039148020000019886021701594156027872699950302031337679266883226630114088158177751613826515360408928566407012953379979743441 : Int) * (11921925966958819787370080823406951326192832717549566987834373880524470032065338568379002415858120994774425898330450628180696606017982353241569663378244957002891 : Int) = (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661 : Int) * 2058567487131 * 5791369989805027129871123952806233205788125889890401487847229020972331634963766978118385555617498435206041706670780215527043538594437953291981770961 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) = N3.frac (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661) (11921925966958819787370080823406951326192832717549566987834373880524470032065338568379002415858120994774425898330450628180696606017982353241569663378244957002891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2058567487131 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-140455768421 : Int) * (-140455768421 : Int) * (4237700099072839850611161 : Int) = (19727822882733580833241 : Int) * 2058567487131 * 2058567487131 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) = N3.frac (19727822882733580833241) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082F03LogY ^ 2) = (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogY) := pow_two q11EdgeS005G025082F03LogY
  have hBridge39 : (q11EdgeS005G025082F03LogY ^ 2) = N3.frac (19727822882733580833241) (4237700099072839850611161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4237700099072839850611161 - (19727822882733580833241 : Int) * 1) * (4237700099072839850611161 : Int) = (4217972276190106269777920 : Int) * 1 * 4237700099072839850611161 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2)) = N3.frac (4217972276190106269777920) (4237700099072839850611161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11921925966958819787370080823406951326192832717549566987834373880524470032065338568379002415858120994774425898330450628180696606017982353241569663378244957002891 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4237700099072839850611161 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (11866425662926289607257618479484991774557378711360090715324048537353924368841081577452260203065046708119282687247538556981982114447837433847821746041467195883520 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4217972276190106269777920 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661 : Int) * 4237700099072839850611161 * (11866425662926289607257618479484991774557378711360090715324048537353924368841081577452260203065046708119282687247538556981982114447837433847821746041467195883520 : Int) = (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661 : Int) * 11921925966958819787370080823406951326192832717549566987834373880524470032065338568379002415858120994774425898330450628180696606017982353241569663378244957002891 * (4217972276190106269777920 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))) = N3.frac (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661) (11866425662926289607257618479484991774557378711360090715324048537353924368841081577452260203065046708119282687247538556981982114447837433847821746041467195883520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11866425662926289607257618479484991774557378711360090715324048537353924368841081577452260203065046708119282687247538556981982114447837433847821746041467195883520 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5933212831463144803628809239742495887278689355680045357662024268676962184420540788726130101532523354059641343623769278490991057223918716923910873020733597941760 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661 : Int) * (5933212831463144803628809239742495887278689355680045357662024268676962184420540788726130101532523354059641343623769278490991057223918716923910873020733597941760 : Int) = (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661 : Int) * 1 * 11866425662926289607257618479484991774557378711360090715324048537353924368841081577452260203065046708119282687247538556981982114447837433847821746041467195883520 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2)))) = N3.frac (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661) (5933212831463144803628809239742495887278689355680045357662024268676962184420540788726130101532523354059641343623769278490991057223918716923910873020733597941760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G025082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G025082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G025082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((239763964839 : Int) * 1099511627776 - (959055859355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082F03LogUp - q11EdgeS005G025082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (959055859355 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (959055859355 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (959055859355 : Int) = (1 : Int) * 1099511627776 * (959055859355 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F03LogUp - q11EdgeS005G025082F03LogDown) / q11EdgeS005G025082F03LogDown) = N3.frac (1) (959055859355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5933212831463144803628809239742495887278689355680045357662024268676962184420540788726130101532523354059641343623769278490991057223918716923910873020733597941760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (8306497964048402725080332935639494242190165097952063500726833976147747058188757104216582142145532695683497881073276989887387480113486203693475222229027037118464 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-49344122747595159082085235783869680054117082675961032274467921862536033348892262488065297946964853538583847403214907080429274680431273448 : Int) * 5933212831463144803628809239742495887278689355680045357662024268676962184420540788726130101532523354059641343623769278490991057223918716923910873020733597941760 - (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661 : Int) * 361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145) * (8306497964048402725080332935639494242190165097952063500726833976147747058188757104216582142145532695683497881073276989887387480113486203693475222229027037118464 : Int) = (-1135266227685164066802325780820397062368394807570707782846193501874678470246490297393815067531931283405159428549758813692807536761223289270324125942947080561879 : Int) * 361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 * 5933212831463144803628809239742495887278689355680045357662024268676962184420540788726130101532523354059641343623769278490991057223918716923910873020733597941760 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))))) = N3.frac (-1135266227685164066802325780820397062368394807570707782846193501874678470246490297393815067531931283405159428549758813692807536761223289270324125942947080561879) (8306497964048402725080332935639494242190165097952063500726833976147747058188757104216582142145532695683497881073276989887387480113486203693475222229027037118464) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8306497964048402725080332935639494242190165097952063500726833976147747058188757104216582142145532695683497881073276989887387480113486203693475222229027037118464 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1135266227685164066802325780820397062368394807570707782846193501874678470246490297393815067531931283405159428549758813692807536761223289270324125942947080561879 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 8306497964048402725080332935639494242190165097952063500726833976147747058188757104216582142145532695683497881073276989887387480113486203693475222229027037118464) * (3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 : Int) = (10440462278720446182906970993908444741890494937316477921534093580960174130142305268000014027585531844569019037615325807179583010426145138319730510337620365747459942378381859901 : Int) * 8306497964048402725080332935639494242190165097952063500726833976147747058188757104216582142145532695683497881073276989887387480113486203693475222229027037118464 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))))) + ((q11EdgeS005G025082F03LogK : Rat) * L2.lo)) = N3.frac (10440462278720446182906970993908444741890494937316477921534093580960174130142305268000014027585531844569019037615325807179583010426145138319730510337620365747459942378381859901) (3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5933212831463144803628809239742495887278689355680045357662024268676962184420540788726130101532523354059641343623769278490991057223918716923910873020733597941760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3775680892749273965945605879836133746450075044523665227603106352794430480994889592825719155520696679856135400487853177221539763687948274406125101013194107781120 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-49344122747595159082085235783869680054117082675961032274467921862536033348892262488065297946964853538583847403214907080429274680431273448 : Int) * 5933212831463144803628809239742495887278689355680045357662024268676962184420540788726130101532523354059641343623769278490991057223918716923910873020733597941760 + (8279698852477773070550263469526458934089145577829165487640322570963960923534008564591154592698026076063130995822583994931410285704062420089676661 : Int) * 361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145) * (3775680892749273965945605879836133746450075044523665227603106352794430480994889592825719155520696679856135400487853177221539763687948274406125101013194107781120 : Int) = (-516030103493245856202517655934454328013945515220769242381170718277869580610587090137831441958159285532863579125793562239099651602744309691601888440077649757831 : Int) * 361040296227614293509100827207310491433333229762039310385212828680827704433911036300013126821984006640647375977667905367484360666875926145 * 5933212831463144803628809239742495887278689355680045357662024268676962184420540788726130101532523354059641343623769278490991057223918716923910873020733597941760 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))))) = N3.frac (-516030103493245856202517655934454328013945515220769242381170718277869580610587090137831441958159285532863579125793562239099651602744309691601888440077649757831) (3775680892749273965945605879836133746450075044523665227603106352794430480994889592825719155520696679856135400487853177221539763687948274406125101013194107781120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3775680892749273965945605879836133746450075044523665227603106352794430480994889592825719155520696679856135400487853177221539763687948274406125101013194107781120 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (959055859355 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (41532489820242013625401664678197471210950825489760317503634169880738735290943785521082910710727663478417489405366384949436937400567431018467376111145135185592320 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-516030103493245856202517655934454328013945515220769242381170718277869580610587090137831441958159285532863579125793562239099651602744309691601888440077649757831 : Int) * 959055859355 + (1 : Int) * 3775680892749273965945605879836133746450075044523665227603106352794430480994889592825719155520696679856135400487853177221539763687948274406125101013194107781120) * (41532489820242013625401664678197471210950825489760317503634169880738735290943785521082910710727663478417489405366384949436937400567431018467376111145135185592320 : Int) = (-5676331138382398817813372023563658442888729605612871841882940673642571293022306614636313832143075945512894952828460465737627580206010491313905199920092346615757 : Int) * 3775680892749273965945605879836133746450075044523665227603106352794430480994889592825719155520696679856135400487853177221539763687948274406125101013194107781120 * 959055859355 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))))) + ((q11EdgeS005G025082F03LogUp - q11EdgeS005G025082F03LogDown) / q11EdgeS005G025082F03LogDown)) = N3.frac (-5676331138382398817813372023563658442888729605612871841882940673642571293022306614636313832143075945512894952828460465737627580206010491313905199920092346615757) (41532489820242013625401664678197471210950825489760317503634169880738735290943785521082910710727663478417489405366384949436937400567431018467376111145135185592320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41532489820242013625401664678197471210950825489760317503634169880738735290943785521082910710727663478417489405366384949436937400567431018467376111145135185592320 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5676331138382398817813372023563658442888729605612871841882940673642571293022306614636313832143075945512894952828460465737627580206010491313905199920092346615757 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 41532489820242013625401664678197471210950825489760317503634169880738735290943785521082910710727663478417489405366384949436937400567431018467376111145135185592320) * (3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 : Int) = (10440462278724587181400583935633154722230961540686520432252613758581048757086339992412523606927454186258818711912967967274805489409220422785087640330764666233786875709354582979 : Int) * 41532489820242013625401664678197471210950825489760317503634169880738735290943785521082910710727663478417489405366384949436937400567431018467376111145135185592320 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))))) + ((q11EdgeS005G025082F03LogUp - q11EdgeS005G025082F03LogDown) / q11EdgeS005G025082F03LogDown)) + ((q11EdgeS005G025082F03LogK : Rat) * L2.hi)) = N3.frac (10440462278724587181400583935633154722230961540686520432252613758581048757086339992412523606927454186258818711912967967274805489409220422785087640330764666233786875709354582979) (3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2898221014745 : Int) * 3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 ≤ (10440462278720446182906970993908444741890494937316477921534093580960174130142305268000014027585531844569019037615325807179583010426145138319730510337620365747459942378381859901 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (10440462278720446182906970993908444741890494937316477921534093580960174130142305268000014027585531844569019037615325807179583010426145138319730510337620365747459942378381859901 : Int) * 1099511627776 < ((2898221014745 : Int)+1) * 3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))))) + ((q11EdgeS005G025082F03LogK : Rat) * L2.lo))) = N3.frac (2898221014745) 1099511627776 := root129_rdn_cert (2898221014745 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2898221014747 : Int)-1) * 3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 < (10440462278724587181400583935633154722230961540686520432252613758581048757086339992412523606927454186258818711912967967274805489409220422785087640330764666233786875709354582979 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (10440462278724587181400583935633154722230961540686520432252613758581048757086339992412523606927454186258818711912967967274805489409220422785087640330764666233786875709354582979 : Int) * 1099511627776 ≤ (2898221014747 : Int) * 3960846883796883928814093082256075974555094288803130865443627346109269646734598686321536131928221080629109325920713896697705974632971860739457713236344832000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))))) + ((q11EdgeS005G025082F03LogUp - q11EdgeS005G025082F03LogDown) / q11EdgeS005G025082F03LogDown)) + ((q11EdgeS005G025082F03LogK : Rat) * L2.hi))) = N3.frac (2898221014747) 1099511627776 := root129_rup_cert (2898221014747 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082F03LogPositive.lo = N3.frac (2898221014745) (1099511627776) := by simp only [q11EdgeS005G025082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082F03LogPositive.hi = N3.frac (2898221014747) (1099511627776) := by simp only [q11EdgeS005G025082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2898221014745 : Int) * 1099511627776 = (2898221014745 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))))) + ((q11EdgeS005G025082F03LogK : Rat) * L2.lo))) = q11EdgeS005G025082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2898221014747 : Int) * 1099511627776 = (2898221014747 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082F03LogY * q11EdgeS005G025082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F03LogY) * q11EdgeS005G025082F03LogP6) / ((1 : Rat) - (q11EdgeS005G025082F03LogY ^ 2))))) + ((q11EdgeS005G025082F03LogUp - q11EdgeS005G025082F03LogDown) / q11EdgeS005G025082F03LogDown)) + ((q11EdgeS005G025082F03LogK : Rat) * L2.hi))) = q11EdgeS005G025082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082F03LogValue : QI := ⟨((2898221014745 : Rat) / 1099511627776), ((2898221014747 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082F03LogValue_exact : logI q11EdgeS005G025082F03LogArgument = q11EdgeS005G025082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082F03LogArgument q11EdgeS005G025082F03LogK q11EdgeS005G025082F03LogPositive q11EdgeS005G025082F03LogValue q11EdgeS005G025082F03LogK_exact q11EdgeS005G025082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F03LogArgument = N3.frac (23675455433175739299399848842323440276512117561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (23675455433175739299399848842323440276512117561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F03LogPositive.lo = N3.frac (2898221014745) (1099511627776) := by simp only [q11EdgeS005G025082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082F03LogPositive.hi = N3.frac (2898221014747) (1099511627776) := by simp only [q11EdgeS005G025082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082F03LogValue.lo = N3.frac (2898221014745) (1099511627776) := by simp only [q11EdgeS005G025082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082F03LogValue.hi = N3.frac (2898221014747) (1099511627776) := by simp only [q11EdgeS005G025082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2898221014745 : Int) * 1099511627776 = (2898221014745 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F03LogPositive.lo = q11EdgeS005G025082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2898221014747 : Int) * 1099511627776 = (2898221014747 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082F03LogPositive.hi = q11EdgeS005G025082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082F03AtanMagnitude : Rat := ((150753430602104905690581 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082F03AtanReduced : Rat := ((30803548413650000000000 : Rat) / 150753430602104905690581)
def q11EdgeS005G025082F03AtanRatio : Rat := ((-27539236947504905690581 : Rat) / 633817270822069622762324)
def q11EdgeS005G025082F03AtanDown : Rat := ((-47773566039 : Rat) / 1099511627776)
def q11EdgeS005G025082F03AtanUp : Rat := ((-23886783019 : Rat) / 549755813888)
def q11EdgeS005G025082F03AtanIndex : Nat := 1
theorem q11EdgeS005G025082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082F03AtanArgument = q11EdgeS005G025082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082F03AtanArgument = N3.frac (150753430602104905690581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 30803548413650000000000 ≤ (150753430602104905690581 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G025082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082F03AtanMagnitude = N3.frac (150753430602104905690581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (150753430602104905690581 : Int) * 30803548413650000000000 = (150753430602104905690581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082F03AtanArgument = q11EdgeS005G025082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082F03AtanMagnitude = q11EdgeS005G025082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G025082F03AtanMagnitude = N3.frac (150753430602104905690581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 30803548413650000000000 < (150753430602104905690581 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 30803548413650000000000 * (150753430602104905690581 : Int) = (30803548413650000000000 : Int) * 1 * (150753430602104905690581 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G025082F03AtanMagnitude) = N3.frac (30803548413650000000000) (150753430602104905690581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G025082F03AtanReduced = N3.frac (30803548413650000000000) (150753430602104905690581) := by simp only [q11EdgeS005G025082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (30803548413650000000000 : Int) * 150753430602104905690581 = (30803548413650000000000 : Int) * 150753430602104905690581 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G025082F03AtanMagnitude) = q11EdgeS005G025082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G025082F03AtanIndex_exact : atIdx q11EdgeS005G025082F03AtanReduced = q11EdgeS005G025082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G025082F03AtanReduced = N3.frac (30803548413650000000000) (150753430602104905690581) := by simp only [q11EdgeS005G025082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (150753430602104905690581 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 150753430602104905690581 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (150753430602104905690581 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (30803548413650000000000 : Int) * 8 < (3 : Int) * 150753430602104905690581 := by decide +kernel
  have hBridge25 : q11EdgeS005G025082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G025082F03AtanIndex]
theorem q11EdgeS005G025082F03AtanRatio_exact : (q11EdgeS005G025082F03AtanReduced - (q11EdgeS005G025082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082F03AtanReduced * ((q11EdgeS005G025082F03AtanIndex : Rat) / 4)) = q11EdgeS005G025082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G025082F03AtanReduced = N3.frac (30803548413650000000000) (150753430602104905690581) := by simp only [q11EdgeS005G025082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G025082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G025082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G025082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (603013722408419622762324 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((30803548413650000000000 : Int) * 4 - (1 : Int) * 150753430602104905690581) * (603013722408419622762324 : Int) = (-27539236947504905690581 : Int) * 150753430602104905690581 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082F03AtanReduced - ((q11EdgeS005G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-27539236947504905690581) (603013722408419622762324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30803548413650000000000 : Int) * (1 : Int) * (150753430602104905690581 : Int) = (7700887103412500000000 : Int) * 150753430602104905690581 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F03AtanReduced * ((q11EdgeS005G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7700887103412500000000) (150753430602104905690581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 150753430602104905690581 + (7700887103412500000000 : Int) * 1) * (150753430602104905690581 : Int) = (158454317705517405690581 : Int) * 1 * 150753430602104905690581 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082F03AtanReduced * ((q11EdgeS005G025082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (158454317705517405690581) (150753430602104905690581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (603013722408419622762324 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (150753430602104905690581 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (633817270822069622762324 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (158454317705517405690581 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-27539236947504905690581 : Int) * 150753430602104905690581 * (633817270822069622762324 : Int) = (-27539236947504905690581 : Int) * 603013722408419622762324 * (158454317705517405690581 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082F03AtanReduced - ((q11EdgeS005G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F03AtanReduced * ((q11EdgeS005G025082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-27539236947504905690581) (633817270822069622762324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082F03AtanRatio = N3.frac (-27539236947504905690581) (633817270822069622762324) := by simp only [q11EdgeS005G025082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (633817270822069622762324 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (633817270822069622762324 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-27539236947504905690581 : Int) * 633817270822069622762324 = (-27539236947504905690581 : Int) * 633817270822069622762324 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082F03AtanReduced - ((q11EdgeS005G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F03AtanReduced * ((q11EdgeS005G025082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082F03AtanDown_exact : rdn q11EdgeS005G025082F03AtanRatio = q11EdgeS005G025082F03AtanDown := by
  have hBridge1 : q11EdgeS005G025082F03AtanRatio = N3.frac (-27539236947504905690581) (633817270822069622762324) := by simp only [q11EdgeS005G025082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (633817270822069622762324 : Nat) := by decide +kernel
  have hInt3 : (-47773566039 : Int) * 633817270822069622762324 ≤ (-27539236947504905690581 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-27539236947504905690581 : Int) * 1099511627776 < ((-47773566039 : Int)+1) * 633817270822069622762324 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082F03AtanRatio) = N3.frac (-47773566039) 1099511627776 := root129_rdn_cert (-47773566039 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-47773566039 : Int) * 1099511627776 = (-47773566039 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082F03AtanRatio) = q11EdgeS005G025082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082F03AtanUp_exact : rup q11EdgeS005G025082F03AtanRatio = q11EdgeS005G025082F03AtanUp := by
  have hBridge1 : q11EdgeS005G025082F03AtanRatio = N3.frac (-27539236947504905690581) (633817270822069622762324) := by simp only [q11EdgeS005G025082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (633817270822069622762324 : Nat) := by decide +kernel
  have hInt3 : ((-47773566038 : Int)-1) * 633817270822069622762324 < (-27539236947504905690581 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-27539236947504905690581 : Int) * 1099511627776 ≤ (-47773566038 : Int) * 633817270822069622762324 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082F03AtanRatio) = N3.frac (-47773566038) 1099511627776 := root129_rup_cert (-47773566038 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F03AtanUp = N3.frac (-23886783019) (549755813888) := by simp only [q11EdgeS005G025082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-47773566038 : Int) * 549755813888 = (-23886783019 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082F03AtanRatio) = q11EdgeS005G025082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082F03AtanH0 : Rat := ((993541286762954780974138589391571188433408491006932660772738464901858157100772550250334355994817155159397057356821454988397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G025082F03AtanH1 : Rat := ((821424755822361150862141131742281355581827605249826105518222538798300392961241371188520565245130409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G025082F03AtanH2 : Rat := ((135864034674349766434664152048941394827144427635069516707524096406647824077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G025082F03AtanH3 : Rat := ((16052948430576114765852843772132524680569930466535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G025082F03AtanH4 : Rat := ((13277643193252176674422247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G025082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F03AtanP1 : Rat := ((2282313612082694149521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G025082F03AtanP2 : Rat := ((5208955423897954510175921482069001504529441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G025082F03AtanP3 : Rat := ((11888469868694281816203339500079840024088192779905623552800547761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G025082F03AtanP4 : Rat := ((27133216608155918960582672078436324370918017952448433965336679154330450466838835772481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G025082F03AtanP5 : Rat := ((61926509604382482333287249966555137177129454556339780407763772063176882123651835599313976248951107351131601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G025082F03AtanP6 : Rat := ((141335715818851834328149458855657331132067021983085910698385303979773845750769363285704322758421593626916722156365810861642113121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G025082F03AtanH6_exact : hsum (-q11EdgeS005G025082F03AtanDown ^ 2) 6 0 = q11EdgeS005G025082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge8 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (-2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082F03AtanH5_exact : hsum (-q11EdgeS005G025082F03AtanDown ^ 2) 5 1 = q11EdgeS005G025082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge8 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (-2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2282313612082694149521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH6)) = q11EdgeS005G025082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F03AtanDown ^ 2) 5 0 q11EdgeS005G025082F03AtanH6 q11EdgeS005G025082F03AtanH5 q11EdgeS005G025082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6528d2ea41ad81c : q11EdgeS005G025082F03AtanH4 = N3.frac (13277643193252176674422247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanH4_exact : hsum (-q11EdgeS005G025082F03AtanDown ^ 2) 4 2 = q11EdgeS005G025082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge8 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (-2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F03AtanH4 = N3.frac (13277643193252176674422247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6528d2ea41ad81c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2282313612082694149521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2282313612082694149521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH5) = N3.frac (-2282313612082694149521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2282313612082694149521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277643193252176674422247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH5)) = N3.frac (13277643193252176674422247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277643193252176674422247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277643193252176674422247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH5)) = q11EdgeS005G025082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F03AtanDown ^ 2) 4 1 q11EdgeS005G025082F03AtanH5 q11EdgeS005G025082F03AtanH4 q11EdgeS005G025082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_46c0ffdc74106369 : q11EdgeS005G025082F03AtanH3 = N3.frac (16052948430576114765852843772132524680569930466535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanH3_exact : hsum (-q11EdgeS005G025082F03AtanDown ^ 2) 3 3 = q11EdgeS005G025082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge8 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (-2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F03AtanH3 = N3.frac (16052948430576114765852843772132524680569930466535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_46c0ffdc74106369
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F03AtanH4 = N3.frac (13277643193252176674422247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6528d2ea41ad81c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2282313612082694149521 : Int) * (13277643193252176674422247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3367082866259619198241341106655505092189643743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH4) = N3.frac (-3367082866259619198241341106655505092189643743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3367082866259619198241341106655505092189643743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16052948430576114765852843772132524680569930466535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH4)) = N3.frac (16052948430576114765852843772132524680569930466535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16052948430576114765852843772132524680569930466535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16052948430576114765852843772132524680569930466535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH4)) = q11EdgeS005G025082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F03AtanDown ^ 2) 3 2 q11EdgeS005G025082F03AtanH4 q11EdgeS005G025082F03AtanH3 q11EdgeS005G025082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e000225afb59d5c : q11EdgeS005G025082F03AtanH2 = N3.frac (135864034674349766434664152048941394827144427635069516707524096406647824077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanH2_exact : hsum (-q11EdgeS005G025082F03AtanDown ^ 2) 2 4 = q11EdgeS005G025082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge8 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (-2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F03AtanH2 = N3.frac (135864034674349766434664152048941394827144427635069516707524096406647824077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e000225afb59d5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F03AtanH3 = N3.frac (16052948430576114765852843772132524680569930466535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_46c0ffdc74106369
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2282313612082694149521 : Int) * (16052948430576114765852843772132524680569930466535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-36637862717165388649951101652666178314366484870628613567916218576779735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH3) = N3.frac (-36637862717165388649951101652666178314366484870628613567916218576779735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-36637862717165388649951101652666178314366484870628613567916218576779735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135864034674349766434664152048941394827144427635069516707524096406647824077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH3)) = N3.frac (135864034674349766434664152048941394827144427635069516707524096406647824077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135864034674349766434664152048941394827144427635069516707524096406647824077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135864034674349766434664152048941394827144427635069516707524096406647824077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH3)) = q11EdgeS005G025082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F03AtanDown ^ 2) 2 3 q11EdgeS005G025082F03AtanH3 q11EdgeS005G025082F03AtanH2 q11EdgeS005G025082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4af58d9f8364a75 : q11EdgeS005G025082F03AtanH1 = N3.frac (821424755822361150862141131742281355581827605249826105518222538798300392961241371188520565245130409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanH1_exact : hsum (-q11EdgeS005G025082F03AtanDown ^ 2) 1 5 = q11EdgeS005G025082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge8 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (-2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F03AtanH1 = N3.frac (821424755822361150862141131742281355581827605249826105518222538798300392961241371188520565245130409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4af58d9f8364a75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F03AtanH2 = N3.frac (135864034674349766434664152048941394827144427635069516707524096406647824077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e000225afb59d5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2282313612082694149521 : Int) * (135864034674349766434664152048941394827144427635069516707524096406647824077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-310084335729743619980741710998736180071211952495070303796160071084733821435080190106612741817117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH2) = N3.frac (-310084335729743619980741710998736180071211952495070303796160071084733821435080190106612741817117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-310084335729743619980741710998736180071211952495070303796160071084733821435080190106612741817117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821424755822361150862141131742281355581827605249826105518222538798300392961241371188520565245130409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH2)) = N3.frac (821424755822361150862141131742281355581827605249826105518222538798300392961241371188520565245130409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821424755822361150862141131742281355581827605249826105518222538798300392961241371188520565245130409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821424755822361150862141131742281355581827605249826105518222538798300392961241371188520565245130409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH2)) = q11EdgeS005G025082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F03AtanDown ^ 2) 1 4 q11EdgeS005G025082F03AtanH2 q11EdgeS005G025082F03AtanH1 q11EdgeS005G025082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5f0b45ae45f96799 : q11EdgeS005G025082F03AtanH0 = N3.frac (993541286762954780974138589391571188433408491006932660772738464901858157100772550250334355994817155159397057356821454988397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanH0_exact : hsum (-q11EdgeS005G025082F03AtanDown ^ 2) 0 6 = q11EdgeS005G025082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge8 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (-2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F03AtanH0 = N3.frac (993541286762954780974138589391571188433408491006932660772738464901858157100772550250334355994817155159397057356821454988397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5f0b45ae45f96799
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F03AtanH1 = N3.frac (821424755822361150862141131742281355581827605249826105518222538798300392961241371188520565245130409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4af58d9f8364a75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2282313612082694149521 : Int) * (821424755822361150862141131742281355581827605249826105518222538798300392961241371188520565245130409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-624916300505026043390291829588383183528239232318391667065387366291177375711309682079105018035909943425663852686329961363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH1) = N3.frac (-624916300505026043390291829588383183528239232318391667065387366291177375711309682079105018035909943425663852686329961363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-624916300505026043390291829588383183528239232318391667065387366291177375711309682079105018035909943425663852686329961363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993541286762954780974138589391571188433408491006932660772738464901858157100772550250334355994817155159397057356821454988397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH1)) = N3.frac (993541286762954780974138589391571188433408491006932660772738464901858157100772550250334355994817155159397057356821454988397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993541286762954780974138589391571188433408491006932660772738464901858157100772550250334355994817155159397057356821454988397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993541286762954780974138589391571188433408491006932660772738464901858157100772550250334355994817155159397057356821454988397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F03AtanDown ^ 2)) * q11EdgeS005G025082F03AtanH1)) = q11EdgeS005G025082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F03AtanDown ^ 2) 0 5 q11EdgeS005G025082F03AtanH1 q11EdgeS005G025082F03AtanH0 q11EdgeS005G025082F03AtanH1_exact hBridge33
theorem q11EdgeS005G025082F03AtanP0_exact : (q11EdgeS005G025082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G025082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a3befe2d7919bfb : q11EdgeS005G025082F03AtanP1 = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanP1_exact : (q11EdgeS005G025082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G025082F03AtanP1 = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a3befe2d7919bfb
  have hBridge2 : q11EdgeS005G025082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge10 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2282313612082694149521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F03AtanP0 * (q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2282313612082694149521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2282313612082694149521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F03AtanP0 * (q11EdgeS005G025082F03AtanDown ^ 2)) = q11EdgeS005G025082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03AtanDown ^ 2) 0 q11EdgeS005G025082F03AtanP0 q11EdgeS005G025082F03AtanP1 q11EdgeS005G025082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cfb7209ade25e0ac : q11EdgeS005G025082F03AtanP2 = N3.frac (5208955423897954510175921482069001504529441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanP2_exact : (q11EdgeS005G025082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G025082F03AtanP2 = N3.frac (5208955423897954510175921482069001504529441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfb7209ade25e0ac
  have hBridge2 : q11EdgeS005G025082F03AtanP1 = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a3befe2d7919bfb
  have hBridge3 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge10 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2282313612082694149521 : Int) * (2282313612082694149521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5208955423897954510175921482069001504529441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F03AtanP1 * (q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (5208955423897954510175921482069001504529441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5208955423897954510175921482069001504529441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5208955423897954510175921482069001504529441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F03AtanP1 * (q11EdgeS005G025082F03AtanDown ^ 2)) = q11EdgeS005G025082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03AtanDown ^ 2) 1 q11EdgeS005G025082F03AtanP1 q11EdgeS005G025082F03AtanP2 q11EdgeS005G025082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d180aff19121394 : q11EdgeS005G025082F03AtanP3 = N3.frac (11888469868694281816203339500079840024088192779905623552800547761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanP3_exact : (q11EdgeS005G025082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G025082F03AtanP3 = N3.frac (11888469868694281816203339500079840024088192779905623552800547761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d180aff19121394
  have hBridge2 : q11EdgeS005G025082F03AtanP2 = N3.frac (5208955423897954510175921482069001504529441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfb7209ade25e0ac
  have hBridge3 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge10 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5208955423897954510175921482069001504529441 : Int) * (2282313612082694149521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11888469868694281816203339500079840024088192779905623552800547761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F03AtanP2 * (q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (11888469868694281816203339500079840024088192779905623552800547761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11888469868694281816203339500079840024088192779905623552800547761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11888469868694281816203339500079840024088192779905623552800547761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F03AtanP2 * (q11EdgeS005G025082F03AtanDown ^ 2)) = q11EdgeS005G025082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03AtanDown ^ 2) 2 q11EdgeS005G025082F03AtanP2 q11EdgeS005G025082F03AtanP3 q11EdgeS005G025082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c040e781ffe35275 : q11EdgeS005G025082F03AtanP4 = N3.frac (27133216608155918960582672078436324370918017952448433965336679154330450466838835772481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanP4_exact : (q11EdgeS005G025082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G025082F03AtanP4 = N3.frac (27133216608155918960582672078436324370918017952448433965336679154330450466838835772481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c040e781ffe35275
  have hBridge2 : q11EdgeS005G025082F03AtanP3 = N3.frac (11888469868694281816203339500079840024088192779905623552800547761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d180aff19121394
  have hBridge3 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge10 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11888469868694281816203339500079840024088192779905623552800547761 : Int) * (2282313612082694149521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27133216608155918960582672078436324370918017952448433965336679154330450466838835772481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F03AtanP3 * (q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (27133216608155918960582672078436324370918017952448433965336679154330450466838835772481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27133216608155918960582672078436324370918017952448433965336679154330450466838835772481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27133216608155918960582672078436324370918017952448433965336679154330450466838835772481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F03AtanP3 * (q11EdgeS005G025082F03AtanDown ^ 2)) = q11EdgeS005G025082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03AtanDown ^ 2) 3 q11EdgeS005G025082F03AtanP3 q11EdgeS005G025082F03AtanP4 q11EdgeS005G025082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4a93b44cd327438b : q11EdgeS005G025082F03AtanP5 = N3.frac (61926509604382482333287249966555137177129454556339780407763772063176882123651835599313976248951107351131601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanP5_exact : (q11EdgeS005G025082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G025082F03AtanP5 = N3.frac (61926509604382482333287249966555137177129454556339780407763772063176882123651835599313976248951107351131601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a93b44cd327438b
  have hBridge2 : q11EdgeS005G025082F03AtanP4 = N3.frac (27133216608155918960582672078436324370918017952448433965336679154330450466838835772481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c040e781ffe35275
  have hBridge3 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge10 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27133216608155918960582672078436324370918017952448433965336679154330450466838835772481 : Int) * (2282313612082694149521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (61926509604382482333287249966555137177129454556339780407763772063176882123651835599313976248951107351131601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F03AtanP4 * (q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (61926509604382482333287249966555137177129454556339780407763772063176882123651835599313976248951107351131601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61926509604382482333287249966555137177129454556339780407763772063176882123651835599313976248951107351131601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (61926509604382482333287249966555137177129454556339780407763772063176882123651835599313976248951107351131601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F03AtanP4 * (q11EdgeS005G025082F03AtanDown ^ 2)) = q11EdgeS005G025082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03AtanDown ^ 2) 4 q11EdgeS005G025082F03AtanP4 q11EdgeS005G025082F03AtanP5 q11EdgeS005G025082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ab432211bf78d483 : q11EdgeS005G025082F03AtanP6 = N3.frac (141335715818851834328149458855657331132067021983085910698385303979773845750769363285704322758421593626916722156365810861642113121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanP6_exact : (q11EdgeS005G025082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G025082F03AtanP6 = N3.frac (141335715818851834328149458855657331132067021983085910698385303979773845750769363285704322758421593626916722156365810861642113121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ab432211bf78d483
  have hBridge2 : q11EdgeS005G025082F03AtanP5 = N3.frac (61926509604382482333287249966555137177129454556339780407763772063176882123651835599313976248951107351131601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a93b44cd327438b
  have hBridge3 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47773566039 : Int) * (-47773566039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2282313612082694149521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F03AtanDown ^ 2) = (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanDown) := pow_two q11EdgeS005G025082F03AtanDown
  have hBridge10 : (q11EdgeS005G025082F03AtanDown ^ 2) = N3.frac (2282313612082694149521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61926509604382482333287249966555137177129454556339780407763772063176882123651835599313976248951107351131601 : Int) * (2282313612082694149521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (141335715818851834328149458855657331132067021983085910698385303979773845750769363285704322758421593626916722156365810861642113121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F03AtanP5 * (q11EdgeS005G025082F03AtanDown ^ 2)) = N3.frac (141335715818851834328149458855657331132067021983085910698385303979773845750769363285704322758421593626916722156365810861642113121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141335715818851834328149458855657331132067021983085910698385303979773845750769363285704322758421593626916722156365810861642113121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (141335715818851834328149458855657331132067021983085910698385303979773845750769363285704322758421593626916722156365810861642113121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F03AtanP5 * (q11EdgeS005G025082F03AtanDown ^ 2)) = q11EdgeS005G025082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F03AtanDown ^ 2) 5 q11EdgeS005G025082F03AtanP5 q11EdgeS005G025082F03AtanP6 q11EdgeS005G025082F03AtanP5_exact hBridge19
def q11EdgeS005G025082F03AtanSeries : QI := ⟨((-745961793856481519818621144086768938406855514377815318472797862536288418293046733651410523822410229195870060742444536098847514490680534350219557975865306412919 : Rat) / (5005 * 2 ^ 520)), ((-745961793840857163125164014895937641578996482654342249022692912858313325975101211733109784893985718919602617722826624473456657847360274162803623067313862838409 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G025082F03AtanShifted : QI := ⟨((330215922552596220030805747393656735545437964575504209610495192208099267567893247664298448190458217566965925664756329770084336593060060534881541689901460326972630200959739961 : Rat) / (477313995361328125 * 2 ^ 520)), ((330215922554086274802974425818471436478068832077990957590855077743834620645969115463249061456576246094906757232628233349133659167850502227414246086958996011252256380807174087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G025082F03AtanPositive : QI := ⟨((2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G025082F03AtanValue : QI := ⟨((376373868471 : Rat) / 274877906944), ((752747736943 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2c43edc2ef3b899f : q11EdgeS005G025082F03AtanSeries.lo = N3.frac (-745961793856481519818621144086768938406855514377815318472797862536288418293046733651410523822410229195870060742444536098847514490680534350219557975865306412919) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1441feacb946e39 : q11EdgeS005G025082F03AtanSeries.hi = N3.frac (-745961793840857163125164014895937641578996482654342249022692912858313325975101211733109784893985718919602617722826624473456657847360274162803623067313862838409) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanSeries_exact : atser q11EdgeS005G025082F03AtanRatio = q11EdgeS005G025082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082F03AtanRatio q11EdgeS005G025082F03AtanDown q11EdgeS005G025082F03AtanUp q11EdgeS005G025082F03AtanH0 q11EdgeS005G025082F03AtanP6 q11EdgeS005G025082F03AtanSeries
    q11EdgeS005G025082F03AtanDown_exact q11EdgeS005G025082F03AtanUp_exact q11EdgeS005G025082F03AtanH0_exact q11EdgeS005G025082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F03AtanDown = N3.frac (-47773566039) (1099511627776) := by simp only [q11EdgeS005G025082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F03AtanUp = N3.frac (-23886783019) (549755813888) := by simp only [q11EdgeS005G025082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F03AtanH0 = N3.frac (993541286762954780974138589391571188433408491006932660772738464901858157100772550250334355994817155159397057356821454988397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5f0b45ae45f96799
  have hBridge7 : q11EdgeS005G025082F03AtanP6 = N3.frac (141335715818851834328149458855657331132067021983085910698385303979773845750769363285704322758421593626916722156365810861642113121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ab432211bf78d483
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-47773566039 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-47773566039 : Int) * (993541286762954780974138589391571188433408491006932660772738464901858157100772550250334355994817155159397057356821454988397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-47465010275643056767638790651436531000593153498983035076252405823864404322064594207302794337948932903737564891058380567020250058249483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanH0) = N3.frac (-47465010275643056767638790651436531000593153498983035076252405823864404322064594207302794337948932903737564891058380567020250058249483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G025082F03AtanDown) = N3.frac (47773566039) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-47773566039) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (47773566039 : Int) * (141335715818851834328149458855657331132067021983085910698385303979773845750769363285704322758421593626916722156365810861642113121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6752111153341255068432135369302858877592294505283019495759766930344815340259379711987577487927224646539127553890556549440442983169601897719 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G025082F03AtanDown) * q11EdgeS005G025082F03AtanP6) = N3.frac (6752111153341255068432135369302858877592294505283019495759766930344815340259379711987577487927224646539127553890556549440442983169601897719) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6752111153341255068432135369302858877592294505283019495759766930344815340259379711987577487927224646539127553890556549440442983169601897719 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6752111153341255068432135369302858877592294505283019495759766930344815340259379711987577487927224646539127553890556549440442983169601897719 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G025082F03AtanDown) * q11EdgeS005G025082F03AtanP6) / (13 : Rat)) = N3.frac (6752111153341255068432135369302858877592294505283019495759766930344815340259379711987577487927224646539127553890556549440442983169601897719) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-47465010275643056767638790651436531000593153498983035076252405823864404322064594207302794337948932903737564891058380567020250058249483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6752111153341255068432135369302858877592294505283019495759766930344815340259379711987577487927224646539127553890556549440442983169601897719 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-745961793856481519818621144086768938406855514377815318472797862536288418293046733651410523822410229195870060742444536098847514490680534350219557975865306412919 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanH0) - (((-q11EdgeS005G025082F03AtanDown) * q11EdgeS005G025082F03AtanP6) / (13 : Rat))) = N3.frac (-745961793856481519818621144086768938406855514377815318472797862536288418293046733651410523822410229195870060742444536098847514490680534350219557975865306412919) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-47465010275643056767638790651436531000593153498983035076252405823864404322064594207302794337948932903737564891058380567020250058249483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6752111153341255068432135369302858877592294505283019495759766930344815340259379711987577487927224646539127553890556549440442983169601897719 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-745961793856481514619495556014002535714111280014613982726731093468363406558026197285902711822687850965435395038481558263719297994951991281078460935271845169289 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanH0) + (((-q11EdgeS005G025082F03AtanDown) * q11EdgeS005G025082F03AtanP6) / (13 : Rat))) = N3.frac (-745961793856481514619495556014002535714111280014613982726731093468363406558026197285902711822687850965435395038481558263719297994951991281078460935271845169289) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-23886783019 : Int) * 1099511627776 - (-47773566039 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G025082F03AtanUp - q11EdgeS005G025082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-745961793856481514619495556014002535714111280014613982726731093468363406558026197285902711822687850965435395038481558263719297994951991281078460935271845169289 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-745961793840857163125164014895937641578996482654342249022692912858313325975101211733109784893985718919602617722826624473456657847360274162803623067313862838409 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanH0) + (((-q11EdgeS005G025082F03AtanDown) * q11EdgeS005G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F03AtanUp - q11EdgeS005G025082F03AtanDown)) = N3.frac (-745961793840857163125164014895937641578996482654342249022692912858313325975101211733109784893985718919602617722826624473456657847360274162803623067313862838409) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G025082F03AtanSeries.lo = N3.frac (-745961793856481519818621144086768938406855514377815318472797862536288418293046733651410523822410229195870060742444536098847514490680534350219557975865306412919) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c43edc2ef3b899f
  have hBridge53 : q11EdgeS005G025082F03AtanSeries.hi = N3.frac (-745961793840857163125164014895937641578996482654342249022692912858313325975101211733109784893985718919602617722826624473456657847360274162803623067313862838409) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1441feacb946e39
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-745961793856481519818621144086768938406855514377815318472797862536288418293046733651410523822410229195870060742444536098847514490680534350219557975865306412919 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-745961793856481519818621144086768938406855514377815318472797862536288418293046733651410523822410229195870060742444536098847514490680534350219557975865306412919 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanH0) - (((-q11EdgeS005G025082F03AtanDown) * q11EdgeS005G025082F03AtanP6) / (13 : Rat))) = q11EdgeS005G025082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-745961793840857163125164014895937641578996482654342249022692912858313325975101211733109784893985718919602617722826624473456657847360274162803623067313862838409 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-745961793840857163125164014895937641578996482654342249022692912858313325975101211733109784893985718919602617722826624473456657847360274162803623067313862838409 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G025082F03AtanDown * q11EdgeS005G025082F03AtanH0) + (((-q11EdgeS005G025082F03AtanDown) * q11EdgeS005G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F03AtanUp - q11EdgeS005G025082F03AtanDown)) = q11EdgeS005G025082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3662349aeed794ec : q11EdgeS005G025082F03AtanShifted.lo = N3.frac (330215922552596220030805747393656735545437964575504209610495192208099267567893247664298448190458217566965925664756329770084336593060060534881541689901460326972630200959739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0435b2450bdd6227 : q11EdgeS005G025082F03AtanShifted.hi = N3.frac (330215922554086274802974425818471436478068832077990957590855077743834620645969115463249061456576246094906757232628233349133659167850502227414246086958996011252256380807174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanShifted_exact : atanS q11EdgeS005G025082F03AtanReduced = q11EdgeS005G025082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082F03AtanReduced q11EdgeS005G025082F03AtanRatio q11EdgeS005G025082F03AtanIndex q11EdgeS005G025082F03AtanSeries q11EdgeS005G025082F03AtanShifted
    q11EdgeS005G025082F03AtanIndex_exact q11EdgeS005G025082F03AtanRatio_exact q11EdgeS005G025082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F03AtanSeries.lo = N3.frac (-745961793856481519818621144086768938406855514377815318472797862536288418293046733651410523822410229195870060742444536098847514490680534350219557975865306412919) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c43edc2ef3b899f
  have hBridge9 : q11EdgeS005G025082F03AtanSeries.hi = N3.frac (-745961793840857163125164014895937641578996482654342249022692912858313325975101211733109784893985718919602617722826624473456657847360274162803623067313862838409) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1441feacb946e39
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-745961793856481519818621144086768938406855514377815318472797862536288418293046733651410523822410229195870060742444536098847514490680534350219557975865306412919 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (330215922552596220030805747393656735545437964575504209610495192208099267567893247664298448190458217566965925664756329770084336593060060534881541689901460326972630200959739961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G025082F03AtanSeries.lo) = N3.frac (330215922552596220030805747393656735545437964575504209610495192208099267567893247664298448190458217566965925664756329770084336593060060534881541689901460326972630200959739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-745961793840857163125164014895937641578996482654342249022692912858313325975101211733109784893985718919602617722826624473456657847360274162803623067313862838409 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (330215922554086274802974425818471436478068832077990957590855077743834620645969115463249061456576246094906757232628233349133659167850502227414246086958996011252256380807174087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G025082F03AtanSeries.hi) = N3.frac (330215922554086274802974425818471436478068832077990957590855077743834620645969115463249061456576246094906757232628233349133659167850502227414246086958996011252256380807174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082F03AtanShifted.lo = N3.frac (330215922552596220030805747393656735545437964575504209610495192208099267567893247664298448190458217566965925664756329770084336593060060534881541689901460326972630200959739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3662349aeed794ec
  have hBridge21 : q11EdgeS005G025082F03AtanShifted.hi = N3.frac (330215922554086274802974425818471436478068832077990957590855077743834620645969115463249061456576246094906757232628233349133659167850502227414246086958996011252256380807174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0435b2450bdd6227
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (330215922552596220030805747393656735545437964575504209610495192208099267567893247664298448190458217566965925664756329770084336593060060534881541689901460326972630200959739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (330215922552596220030805747393656735545437964575504209610495192208099267567893247664298448190458217566965925664756329770084336593060060534881541689901460326972630200959739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G025082F03AtanSeries.lo) = q11EdgeS005G025082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (330215922554086274802974425818471436478068832077990957590855077743834620645969115463249061456576246094906757232628233349133659167850502227414246086958996011252256380807174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (330215922554086274802974425818471436478068832077990957590855077743834620645969115463249061456576246094906757232628233349133659167850502227414246086958996011252256380807174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G025082F03AtanSeries.hi) = q11EdgeS005G025082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ca02e9bd7fcf9d74 : q11EdgeS005G025082F03AtanPositive.lo = N3.frac (2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7c0a11cb977e3fb : q11EdgeS005G025082F03AtanPositive.hi = N3.frac (2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F03AtanPositive_exact : atanP q11EdgeS005G025082F03AtanMagnitude = q11EdgeS005G025082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082F03AtanMagnitude q11EdgeS005G025082F03AtanReduced q11EdgeS005G025082F03AtanShifted q11EdgeS005G025082F03AtanPositive
    q11EdgeS005G025082F03AtanReduced_exact q11EdgeS005G025082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F03AtanMagnitude = N3.frac (150753430602104905690581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 30803548413650000000000 < (150753430602104905690581 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G025082F03AtanShifted.lo = N3.frac (330215922552596220030805747393656735545437964575504209610495192208099267567893247664298448190458217566965925664756329770084336593060060534881541689901460326972630200959739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3662349aeed794ec
  have hBridge24 : q11EdgeS005G025082F03AtanShifted.hi = N3.frac (330215922554086274802974425818471436478068832077990957590855077743834620645969115463249061456576246094906757232628233349133659167850502227414246086958996011252256380807174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0435b2450bdd6227
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (330215922554086274802974425818471436478068832077990957590855077743834620645969115463249061456576246094906757232628233349133659167850502227414246086958996011252256380807174087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082F03AtanShifted.hi) = N3.frac (2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (330215922552596220030805747393656735545437964575504209610495192208099267567893247664298448190458217566965925664756329770084336593060060534881541689901460326972630200959739961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082F03AtanShifted.lo) = N3.frac (2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G025082F03AtanPositive.lo = N3.frac (2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca02e9bd7fcf9d74
  have hBridge46 : q11EdgeS005G025082F03AtanPositive.hi = N3.frac (2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7c0a11cb977e3fb
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082F03AtanShifted.hi) = q11EdgeS005G025082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082F03AtanShifted.lo) = q11EdgeS005G025082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G025082F03AtanValue_exact : atanI q11EdgeS005G025082F03AtanArgument = q11EdgeS005G025082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082F03AtanArgument q11EdgeS005G025082F03AtanMagnitude q11EdgeS005G025082F03AtanPositive q11EdgeS005G025082F03AtanValue
    q11EdgeS005G025082F03AtanMagnitude_exact q11EdgeS005G025082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F03AtanArgument = N3.frac (150753430602104905690581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 30803548413650000000000 ≤ (150753430602104905690581 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G025082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F03AtanPositive.lo = N3.frac (2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca02e9bd7fcf9d74
  have hBridge10 : q11EdgeS005G025082F03AtanPositive.hi = N3.frac (2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7c0a11cb977e3fb
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1505495473884 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1114935695930038894958739293675309099010492171756882021401347774877819413547402662731432826588698025241950747330946999948876487808622642567002024122600427030328577462766665728 rfl
  have hInt13 : (2243269963941524495194022088388795058736312591692223104396676291886456174263442179271040488287855681848057334544910999363114031438786397262263950799553775560246068033875716153 : Int) * 1099511627776 < ((1505495473884 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 523396303321980110982862149586904276673937172287671905735039554854295551553136951987643854620417005412068038074896815591236749092592996656188903935882260969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G025082F03AtanPositive.lo) = N3.frac (1505495473884) 1099511627776 := root129_rdn_cert (1505495473884 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1505495473886 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1114936253707425742203320462411384257515582508923639948794813424638706526463732981379568277054531262773804386395485802295014130386720267711074368991010581379257458715938258943 rfl
  have hInt17 : (2243269963943014549974382426809869854698651466411020919255458324142414296977199983718651676379476408449593549518828478095433447940606058032497221381117389440641648854015563719 : Int) * 1099511627776 ≤ (1505495473886 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 523395745544593263738280980850829118168846835120913978341573905093408438636806633339508404154583767880214399010358013245099106514495371512116559067472106620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G025082F03AtanPositive.hi) = N3.frac (1505495473886) 1099511627776 := root129_rup_cert (1505495473886 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G025082F03AtanValue.lo = N3.frac (376373868471) (274877906944) := by simp only [q11EdgeS005G025082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G025082F03AtanValue.hi = N3.frac (752747736943) (549755813888) := by simp only [q11EdgeS005G025082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1505495473884 : Int) * 274877906944 = (376373868471 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G025082F03AtanPositive.lo) = q11EdgeS005G025082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1505495473886 : Int) * 549755813888 = (752747736943 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G025082F03AtanPositive.hi) = q11EdgeS005G025082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G025082F03 : EV := ⟨⟨((2405522140055 : Rat) / 1099511627776), ((2405522140061 : Rat) / 1099511627776)⟩, ⟨((2898221014745 : Rat) / 2199023255552), ((2898221014747 : Rat) / 2199023255552)⟩, ⟨((376373868471 : Rat) / 274877906944), ((752747736943 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G025082F03AtU_exact : edge q11EdgeS005G025082F03U q11EdgeS005G025082Y = q11EdgeS005G025082F03 := by
  refine q11Edge082_exact q11EdgeS005G025082F03U q11EdgeS005G025082Y q11EdgeS005G025082F03LogArgument q11EdgeS005G025082F03AtanArgument q11EdgeS005G025082F03LogValue q11EdgeS005G025082F03AtanValue q11EdgeS005G025082F03
    q11EdgeS005G025082F03LogArgument_exact q11EdgeS005G025082F03AtanArgument_exact q11EdgeS005G025082F03LogValue_exact q11EdgeS005G025082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F03U = N3.frac (150753430602104905690581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 41187662129710700845000 ≤ (150753430602104905690581 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G025082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082F03LogValue.lo = N3.frac (2898221014745) (1099511627776) := by simp only [q11EdgeS005G025082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082F03LogValue.hi = N3.frac (2898221014747) (1099511627776) := by simp only [q11EdgeS005G025082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2898221014745 : Int) * (2199023255552 : Int) = (2898221014745 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.lo) = N3.frac (2898221014745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2898221014747 : Int) * (2199023255552 : Int) = (2898221014747 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.hi) = N3.frac (2898221014747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082F03AtanValue.lo = N3.frac (376373868471) (274877906944) := by simp only [q11EdgeS005G025082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082F03AtanValue.hi = N3.frac (752747736943) (549755813888) := by simp only [q11EdgeS005G025082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2898221014745 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (699197759193 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.lo) - (1 : Rat)) = N3.frac (699197759193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (150753430602104905690581 : Int) * (699197759193 : Int) * (90572626865052247076103457341440000 : Int) = (105406460867649182847966829406261133 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.lo) - (1 : Rat))) = N3.frac (105406460867649182847966829406261133) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (376373868471 : Int) * (17689966184580517007051456512 : Int) = (18115079186061227814108046875 : Int) * 8237532425942140169 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082F03AtanValue.lo) = N3.frac (18115079186061227814108046875) (17689966184580517007051456512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((105406460867649182847966829406261133 : Int) * 17689966184580517007051456512 + (18115079186061227814108046875 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (198155666300282669256200029406261133 : Int) * 90572626865052247076103457341440000 * 17689966184580517007051456512 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F03AtanValue.lo)) = N3.frac (198155666300282669256200029406261133) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2898221014747 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (699197759195 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.hi) - (1 : Rat)) = N3.frac (699197759195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (18114525373010449415220691468288000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (150753430602104905690581 : Int) * (699197759195 : Int) * (18114525373010449415220691468288000 : Int) = (21081292173590137941834207843528459 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.hi) - (1 : Rat))) = N3.frac (21081292173590137941834207843528459) (18114525373010449415220691468288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (752747736943 : Int) * (35379932369161034014102913024 : Int) = (36230158372170586172612421875 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082F03AtanValue.hi) = N3.frac (36230158372170586172612421875) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18114525373010449415220691468288000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (18114525373010449415220691468288000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((21081292173590137941834207843528459 : Int) * 35379932369161034014102913024 + (36230158372170586172612421875 : Int) * 18114525373010449415220691468288000) * (18114525373010449415220691468288000 : Int) = (39631133260141478062211767843528459 : Int) * 18114525373010449415220691468288000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F03AtanValue.hi)) = N3.frac (39631133260141478062211767843528459) (18114525373010449415220691468288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt79 : (2405522140055 : Int) * 90572626865052247076103457341440000 ≤ (198155666300282669256200029406261133 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (198155666300282669256200029406261133 : Int) * 1099511627776 < ((2405522140055 : Int)+1) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F03AtanValue.lo))) = N3.frac (2405522140055) 1099511627776 := root129_rdn_cert (2405522140055 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18114525373010449415220691468288000 : Nat) := by decide +kernel
  have hInt83 : ((2405522140061 : Int)-1) * 18114525373010449415220691468288000 < (39631133260141478062211767843528459 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (39631133260141478062211767843528459 : Int) * 1099511627776 ≤ (2405522140061 : Int) * 18114525373010449415220691468288000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F03AtanValue.hi))) = N3.frac (2405522140061) 1099511627776 := root129_rup_cert (2405522140061 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082F03.g.lo = N3.frac (2405522140055) (1099511627776) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2405522140055 : Int) * 1099511627776 = (2405522140055 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F03AtanValue.lo))) = q11EdgeS005G025082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082F03.g.hi = N3.frac (2405522140061) (1099511627776) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2405522140061 : Int) * 1099511627776 = (2405522140061 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F03AtanValue.hi))) = q11EdgeS005G025082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082F03.l.lo = N3.frac (2898221014745) (2199023255552) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2898221014745 : Int) * 2199023255552 = (2898221014745 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.lo) = q11EdgeS005G025082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082F03.l.hi = N3.frac (2898221014747) (2199023255552) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2898221014747 : Int) * 2199023255552 = (2898221014747 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F03LogValue.hi) = q11EdgeS005G025082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082F03.a.lo = N3.frac (376373868471) (274877906944) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (376373868471 : Int) * 274877906944 = (376373868471 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082F03AtanValue.lo = q11EdgeS005G025082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082F03.a.hi = N3.frac (752747736943) (549755813888) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (752747736943 : Int) * 549755813888 = (752747736943 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082F03AtanValue.hi = q11EdgeS005G025082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082F03_exact : edge (q11EdgeS005G025082X + frequencyEdge 3) q11EdgeS005G025082Y = q11EdgeS005G025082F03 := by
  rw [q11EdgeS005G025082F03U_exact]
  exact q11EdgeS005G025082F03AtU_exact

end Li2Lean.P0.Q11Data
end
