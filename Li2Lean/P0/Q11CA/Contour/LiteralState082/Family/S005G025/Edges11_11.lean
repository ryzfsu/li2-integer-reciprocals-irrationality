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

def q11EdgeS005G025082F02U : Rat := ((109565768472394204845581 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082F02LogArgument : Rat := ((12953516215818371359973414614104743540055227561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082F02AtanArgument : Rat := ((109565768472394204845581 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082F02U_exact : q11EdgeS005G025082X + frequencyEdge 2 = q11EdgeS005G025082F02U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 2 + (5 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (109565768472394204845581 : Int) * 41187662129710700845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X + frequencyEdge 2) = N3.frac (109565768472394204845581) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082F02U = N3.frac (109565768472394204845581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (109565768472394204845581 : Int) * 41187662129710700845000 = (109565768472394204845581 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X + frequencyEdge 2) = q11EdgeS005G025082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082F02LogArgument_exact : q11EdgeS005G025082F02U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082F02LogArgument := by
  have hBridge1 : q11EdgeS005G025082F02U = N3.frac (109565768472394204845581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (109565768472394204845581 : Int) * (109565768472394204845581 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (12004657620946291928467092114104743540055227561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F02U * q11EdgeS005G025082F02U) = N3.frac (12004657620946291928467092114104743540055227561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02U ^ 2) = (q11EdgeS005G025082F02U * q11EdgeS005G025082F02U) := pow_two q11EdgeS005G025082F02U
  have hBridge8 : (q11EdgeS005G025082F02U ^ 2) = N3.frac (12004657620946291928467092114104743540055227561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((12004657620946291928467092114104743540055227561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (12953516215818371359973414614104743540055227561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082F02U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (12953516215818371359973414614104743540055227561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082F02LogArgument = N3.frac (12953516215818371359973414614104743540055227561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12953516215818371359973414614104743540055227561 : Int) * 1696423511711205025198814693701083714025000000 = (12953516215818371359973414614104743540055227561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082F02U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082F02AtanArgument_exact : q11EdgeS005G025082F02U / q11EdgeS005G025082Y = q11EdgeS005G025082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G025082F02U = N3.frac (109565768472394204845581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (109565768472394204845581 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (109565768472394204845581 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F02U / q11EdgeS005G025082Y) = N3.frac (109565768472394204845581) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082F02AtanArgument = N3.frac (109565768472394204845581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (109565768472394204845581 : Int) * 30803548413650000000000 = (109565768472394204845581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F02U / q11EdgeS005G025082Y) = q11EdgeS005G025082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082F02LogK : Int := 3
def q11EdgeS005G025082F02LogDown : Rat := ((131181696389 : Rat) / 137438953472)
def q11EdgeS005G025082F02LogUp : Rat := ((1049453571113 : Rat) / 1099511627776)
def q11EdgeS005G025082F02LogY : Rat := ((-6257257083 : Rat) / 268620649861)
theorem q11EdgeS005G025082F02LogK_exact : logRed q11EdgeS005G025082F02LogArgument = q11EdgeS005G025082F02LogK := by
  have hBridge1 : q11EdgeS005G025082F02LogArgument = N3.frac (12953516215818371359973414614104743540055227561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-205558767678851591328613728265451769437529959 : Int) * 12953516215818371359973414614104743540055227561 + (1569601465701059220433979226663549024758669660 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082F02LogArgument.num = (12953516215818371359973414614104743540055227561 : Int) ∧ q11EdgeS005G025082F02LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (-205558767678851591328613728265451769437529959) (1569601465701059220433979226663549024758669660) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 12953516215818371359973414614104743540055227561 := by decide +kernel
  have hInt6 : (12953516215818371359973414614104743540055227561 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 12953516215818371359973414614104743540055227561 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hInt9 : (1696423511711205025198814693701083714025000000 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1696423511711205025198814693701083714025000000 = 150 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13571388093689640201590517549608669712200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12953516215818371359973414614104743540055227561 : Int) * 1 * (13571388093689640201590517549608669712200000000 : Int) = (12953516215818371359973414614104743540055227561 : Int) * 1696423511711205025198814693701083714025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F02LogArgument / pow2z (3 : Int)) = N3.frac (12953516215818371359973414614104743540055227561) (13571388093689640201590517549608669712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13571388093689640201590517549608669712200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (12953516215818371359973414614104743540055227561 : Int) * 3 ≤ (4 : Int) * 13571388093689640201590517549608669712200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G025082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (13571388093689640201590517549608669712200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 13571388093689640201590517549608669712200000000 ≤ (12953516215818371359973414614104743540055227561 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (153 : Int) - 150 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12953516215818371359973414614104743540055227561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G025082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G025082F02LogDown_exact : rdn (q11EdgeS005G025082F02LogArgument / pow2z q11EdgeS005G025082F02LogK) = q11EdgeS005G025082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F02LogArgument = N3.frac (12953516215818371359973414614104743540055227561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13571388093689640201590517549608669712200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12953516215818371359973414614104743540055227561 : Int) * 1 * (13571388093689640201590517549608669712200000000 : Int) = (12953516215818371359973414614104743540055227561 : Int) * 1696423511711205025198814693701083714025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F02LogArgument / pow2z q11EdgeS005G025082F02LogK) = N3.frac (12953516215818371359973414614104743540055227561) (13571388093689640201590517549608669712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13571388093689640201590517549608669712200000000 : Nat) := by decide +kernel
  have hInt17 : (1049453571112 : Int) * 13571388093689640201590517549608669712200000000 ≤ (12953516215818371359973414614104743540055227561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12953516215818371359973414614104743540055227561 : Int) * 1099511627776 < ((1049453571112 : Int)+1) * 13571388093689640201590517549608669712200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082F02LogArgument / pow2z q11EdgeS005G025082F02LogK)) = N3.frac (1049453571112) 1099511627776 := root129_rdn_cert (1049453571112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F02LogDown = N3.frac (131181696389) (137438953472) := by simp only [q11EdgeS005G025082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1049453571112 : Int) * 137438953472 = (131181696389 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082F02LogArgument / pow2z q11EdgeS005G025082F02LogK)) = q11EdgeS005G025082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F02LogUp_exact : rup (q11EdgeS005G025082F02LogArgument / pow2z q11EdgeS005G025082F02LogK) = q11EdgeS005G025082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G025082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F02LogArgument = N3.frac (12953516215818371359973414614104743540055227561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13571388093689640201590517549608669712200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12953516215818371359973414614104743540055227561 : Int) * 1 * (13571388093689640201590517549608669712200000000 : Int) = (12953516215818371359973414614104743540055227561 : Int) * 1696423511711205025198814693701083714025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F02LogArgument / pow2z q11EdgeS005G025082F02LogK) = N3.frac (12953516215818371359973414614104743540055227561) (13571388093689640201590517549608669712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13571388093689640201590517549608669712200000000 : Nat) := by decide +kernel
  have hInt17 : ((1049453571113 : Int)-1) * 13571388093689640201590517549608669712200000000 < (12953516215818371359973414614104743540055227561 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (12953516215818371359973414614104743540055227561 : Int) * 1099511627776 ≤ (1049453571113 : Int) * 13571388093689640201590517549608669712200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082F02LogArgument / pow2z q11EdgeS005G025082F02LogK)) = N3.frac (1049453571113) 1099511627776 := root129_rup_cert (1049453571113 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082F02LogUp = N3.frac (1049453571113) (1099511627776) := by simp only [q11EdgeS005G025082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1049453571113 : Int) * 1099511627776 = (1049453571113 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082F02LogArgument / pow2z q11EdgeS005G025082F02LogK)) = q11EdgeS005G025082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082F02LogY_exact : logCoordinate q11EdgeS005G025082F02LogDown = q11EdgeS005G025082F02LogY := by
  have hBridge1 : q11EdgeS005G025082F02LogDown = N3.frac (131181696389) (137438953472) := by simp only [q11EdgeS005G025082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((131181696389 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-6257257083 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082F02LogDown - (1 : Rat)) = N3.frac (-6257257083) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((131181696389 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (268620649861 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082F02LogDown + (1 : Rat)) = N3.frac (268620649861) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-6257257083 : Int) * 137438953472 * (268620649861 : Int) = (-6257257083 : Int) * 137438953472 * (268620649861 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082F02LogDown - (1 : Rat)) / (q11EdgeS005G025082F02LogDown + (1 : Rat))) = N3.frac (-6257257083) (268620649861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082F02LogDown = ((q11EdgeS005G025082F02LogDown - (1 : Rat)) / (q11EdgeS005G025082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082F02LogDown = N3.frac (-6257257083) (268620649861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-6257257083 : Int) * 268620649861 = (-6257257083 : Int) * 268620649861 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082F02LogDown = q11EdgeS005G025082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082F02LogH0 : Rat := ((9782334931120967546571791051976100366155434464602302781345337809291891535468147884925696569837830703501879907862876 : Rat) / 9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005)
def q11EdgeS005G025082F02LogH1 : Rat := ((135589666207901402234631098128644898587859517592441134372492024116176694610497953438489376517 : Rat) / 406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215)
def q11EdgeS005G025082F02LogH2 : Rat := ((375841501821233017337320880785426710252852782285058631388474280154336 : Rat) / 1878479141074610695506171974213715669282560912422913771998917216565805)
def q11EdgeS005G025082F02LogH3 : Rat := ((5208838715501239929821891419146325758253098805 : Rat) / 36446482620682764147237607261156886947507307287)
def q11EdgeS005G025082F02LogH4 : Rat := ((72189088022275485048412 : Rat) / 649413481785713633873889)
def q11EdgeS005G025082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F02LogP1 : Rat := ((39153266202753668889 : Rat) / 72157053531745959319321)
def q11EdgeS005G025082F02LogP2 : Rat := ((1532978254343692702082933195950246494321 : Rat) / 5206640374383252021033943894450983849643901041)
def q11EdgeS005G025082F02LogP3 : Rat := ((60021105675351221182150133604958881587320435813493052879369 : Rat) / 375695828214922139101234394842743133856512182484582754399783443313161)
def q11EdgeS005G025082F02LogP4 : Rat := ((2350022328290635392821398861317965355877804256456946272210148171159350285251041 : Rat) / 27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681)
def q11EdgeS005G025082F02LogP5 : Rat := ((92011049801978221876147065904813760398932711461812409101578864004574814626481692042063267156563449 : Rat) / 1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601)
def q11EdgeS005G025082F02LogP6 : Rat := ((3602533126491678573003386541956002408893148935101773624374226645161873893475650878659209487126954294025848061665838161 : Rat) / 141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921)
theorem q11EdgeS005G025082F02LogH6_exact : hsum (q11EdgeS005G025082F02LogY ^ 2) 6 0 = q11EdgeS005G025082F02LogH6 := by
  have hBridge1 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge8 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082F02LogH5_exact : hsum (q11EdgeS005G025082F02LogY ^ 2) 5 1 = q11EdgeS005G025082F02LogH5 := by
  have hBridge1 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge8 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39153266202753668889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 72157053531745959319321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH6)) = q11EdgeS005G025082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 5 0 q11EdgeS005G025082F02LogH6 q11EdgeS005G025082F02LogH5 q11EdgeS005G025082F02LogH6_exact hBridge32
theorem q11EdgeS005G025082F02LogH4_exact : hsum (q11EdgeS005G025082F02LogY ^ 2) 4 2 = q11EdgeS005G025082F02LogH4 := by
  have hBridge1 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge8 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F02LogH4 = N3.frac (72189088022275485048412) (649413481785713633873889) := by simp only [q11EdgeS005G025082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39153266202753668889 : Int) * (1 : Int) * (72157053531745959319321 : Int) = (3559387836613969899 : Int) * 72157053531745959319321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH5) = N3.frac (3559387836613969899) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (649413481785713633873889 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72157053531745959319321 + (3559387836613969899 : Int) * 9) * (649413481785713633873889 : Int) = (72189088022275485048412 : Int) * 9 * 72157053531745959319321 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH5)) = N3.frac (72189088022275485048412) (649413481785713633873889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649413481785713633873889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (649413481785713633873889 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72189088022275485048412 : Int) * 649413481785713633873889 = (72189088022275485048412 : Int) * 649413481785713633873889 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH5)) = q11EdgeS005G025082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 4 1 q11EdgeS005G025082F02LogH5 q11EdgeS005G025082F02LogH4 q11EdgeS005G025082F02LogH5_exact hBridge32
theorem q11EdgeS005G025082F02LogH3_exact : hsum (q11EdgeS005G025082F02LogY ^ 2) 3 3 = q11EdgeS005G025082F02LogH3 := by
  have hBridge1 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge8 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F02LogH3 = N3.frac (5208838715501239929821891419146325758253098805) (36446482620682764147237607261156886947507307287) := by simp only [q11EdgeS005G025082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F02LogH4 = N3.frac (72189088022275485048412) (649413481785713633873889) := by simp only [q11EdgeS005G025082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (649413481785713633873889 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5206640374383252021033943894450983849643901041 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39153266202753668889 : Int) * (72189088022275485048412 : Int) * (5206640374383252021033943894450983849643901041 : Int) = (314048731141129826849646385048844087028252 : Int) * 72157053531745959319321 * 649413481785713633873889 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH4) = N3.frac (314048731141129826849646385048844087028252) (5206640374383252021033943894450983849643901041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5206640374383252021033943894450983849643901041 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (36446482620682764147237607261156886947507307287 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5206640374383252021033943894450983849643901041 + (314048731141129826849646385048844087028252 : Int) * 7) * (36446482620682764147237607261156886947507307287 : Int) = (5208838715501239929821891419146325758253098805 : Int) * 7 * 5206640374383252021033943894450983849643901041 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH4)) = N3.frac (5208838715501239929821891419146325758253098805) (36446482620682764147237607261156886947507307287) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36446482620682764147237607261156886947507307287 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36446482620682764147237607261156886947507307287 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5208838715501239929821891419146325758253098805 : Int) * 36446482620682764147237607261156886947507307287 = (5208838715501239929821891419146325758253098805 : Int) * 36446482620682764147237607261156886947507307287 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH4)) = q11EdgeS005G025082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 3 2 q11EdgeS005G025082F02LogH4 q11EdgeS005G025082F02LogH3 q11EdgeS005G025082F02LogH4_exact hBridge32
theorem q11EdgeS005G025082F02LogH2_exact : hsum (q11EdgeS005G025082F02LogY ^ 2) 2 4 = q11EdgeS005G025082F02LogH2 := by
  have hBridge1 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge8 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F02LogH2 = N3.frac (375841501821233017337320880785426710252852782285058631388474280154336) (1878479141074610695506171974213715669282560912422913771998917216565805) := by simp only [q11EdgeS005G025082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F02LogH3 = N3.frac (5208838715501239929821891419146325758253098805) (36446482620682764147237607261156886947507307287) := by simp only [q11EdgeS005G025082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36446482620682764147237607261156886947507307287 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (375695828214922139101234394842743133856512182484582754399783443313161 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39153266202753668889 : Int) * (5208838715501239929821891419146325758253098805 : Int) * (375695828214922139101234394842743133856512182484582754399783443313161 : Int) = (29134721262175647217297188536715279268119960095175397738167368235 : Int) * 72157053531745959319321 * 36446482620682764147237607261156886947507307287 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH3) = N3.frac (29134721262175647217297188536715279268119960095175397738167368235) (375695828214922139101234394842743133856512182484582754399783443313161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (375695828214922139101234394842743133856512182484582754399783443313161 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1878479141074610695506171974213715669282560912422913771998917216565805 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 375695828214922139101234394842743133856512182484582754399783443313161 + (29134721262175647217297188536715279268119960095175397738167368235 : Int) * 5) * (1878479141074610695506171974213715669282560912422913771998917216565805 : Int) = (375841501821233017337320880785426710252852782285058631388474280154336 : Int) * 5 * 375695828214922139101234394842743133856512182484582754399783443313161 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH3)) = N3.frac (375841501821233017337320880785426710252852782285058631388474280154336) (1878479141074610695506171974213715669282560912422913771998917216565805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1878479141074610695506171974213715669282560912422913771998917216565805 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1878479141074610695506171974213715669282560912422913771998917216565805 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (375841501821233017337320880785426710252852782285058631388474280154336 : Int) * 1878479141074610695506171974213715669282560912422913771998917216565805 = (375841501821233017337320880785426710252852782285058631388474280154336 : Int) * 1878479141074610695506171974213715669282560912422913771998917216565805 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH3)) = q11EdgeS005G025082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 2 3 q11EdgeS005G025082F02LogH3 q11EdgeS005G025082F02LogH2 q11EdgeS005G025082F02LogH3_exact hBridge32
theorem q11EdgeS005G025082F02LogH1_exact : hsum (q11EdgeS005G025082F02LogY ^ 2) 1 5 = q11EdgeS005G025082F02LogH1 := by
  have hBridge1 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge8 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F02LogH1 = N3.frac (135589666207901402234631098128644898587859517592441134372492024116176694610497953438489376517) (406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215) := by simp only [q11EdgeS005G025082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F02LogH2 = N3.frac (375841501821233017337320880785426710252852782285058631388474280154336) (1878479141074610695506171974213715669282560912422913771998917216565805) := by simp only [q11EdgeS005G025082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1878479141074610695506171974213715669282560912422913771998917216565805 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (135545519940788853842058705611125883622274070227308643043769715920020100245525910843004418405 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39153266202753668889 : Int) * (375841501821233017337320880785426710252852782285058631388474280154336 : Int) * (135545519940788853842058705611125883622274070227308643043769715920020100245525910843004418405 : Int) = (14715422370849464190797505839671655195149121710830442907436065385531454990680865161652704 : Int) * 72157053531745959319321 * 1878479141074610695506171974213715669282560912422913771998917216565805 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH2) = N3.frac (14715422370849464190797505839671655195149121710830442907436065385531454990680865161652704) (135545519940788853842058705611125883622274070227308643043769715920020100245525910843004418405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (135545519940788853842058705611125883622274070227308643043769715920020100245525910843004418405 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 135545519940788853842058705611125883622274070227308643043769715920020100245525910843004418405 + (14715422370849464190797505839671655195149121710830442907436065385531454990680865161652704 : Int) * 3) * (406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215 : Int) = (135589666207901402234631098128644898587859517592441134372492024116176694610497953438489376517 : Int) * 3 * 135545519940788853842058705611125883622274070227308643043769715920020100245525910843004418405 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH2)) = N3.frac (135589666207901402234631098128644898587859517592441134372492024116176694610497953438489376517) (406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (135589666207901402234631098128644898587859517592441134372492024116176694610497953438489376517 : Int) * 406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215 = (135589666207901402234631098128644898587859517592441134372492024116176694610497953438489376517 : Int) * 406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH2)) = q11EdgeS005G025082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 1 4 q11EdgeS005G025082F02LogH2 q11EdgeS005G025082F02LogH1 q11EdgeS005G025082F02LogH2_exact hBridge32
theorem q11EdgeS005G025082F02LogH0_exact : hsum (q11EdgeS005G025082F02LogY ^ 2) 0 6 = q11EdgeS005G025082F02LogH0 := by
  have hBridge1 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge8 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082F02LogH0 = N3.frac (9782334931120967546571791051976100366155434464602302781345337809291891535468147884925696569837830703501879907862876) (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005) := by simp only [q11EdgeS005G025082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082F02LogH1 = N3.frac (135589666207901402234631098128644898587859517592441134372492024116176694610497953438489376517) (406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215) := by simp only [q11EdgeS005G025082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39153266202753668889 : Int) * (135589666207901402234631098128644898587859517592441134372492024116176694610497953438489376517 : Int) * (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 : Int) = (1769592765126825730184126313714044764330407785823459876204334503627628558176761723702720690607956198890623359871 : Int) * 72157053531745959319321 * 406636559822366561526176116833377650866822210681925929131309147760060300736577732529013255215 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH1) = N3.frac (1769592765126825730184126313714044764330407785823459876204334503627628558176761723702720690607956198890623359871) (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 + (1769592765126825730184126313714044764330407785823459876204334503627628558176761723702720690607956198890623359871 : Int) * 1) * (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 : Int) = (9782334931120967546571791051976100366155434464602302781345337809291891535468147884925696569837830703501879907862876 : Int) * 1 * 9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH1)) = N3.frac (9782334931120967546571791051976100366155434464602302781345337809291891535468147884925696569837830703501879907862876) (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9782334931120967546571791051976100366155434464602302781345337809291891535468147884925696569837830703501879907862876 : Int) * 9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 = (9782334931120967546571791051976100366155434464602302781345337809291891535468147884925696569837830703501879907862876 : Int) * 9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082F02LogY ^ 2) * q11EdgeS005G025082F02LogH1)) = q11EdgeS005G025082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 0 5 q11EdgeS005G025082F02LogH1 q11EdgeS005G025082F02LogH0 q11EdgeS005G025082F02LogH1_exact hBridge32
theorem q11EdgeS005G025082F02LogP0_exact : (q11EdgeS005G025082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F02LogP0 := by
  have hBridge1 : q11EdgeS005G025082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082F02LogP1_exact : (q11EdgeS005G025082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F02LogP1 := by
  have hBridge1 : q11EdgeS005G025082F02LogP1 = N3.frac (39153266202753668889) (72157053531745959319321) := by simp only [q11EdgeS005G025082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge10 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (39153266202753668889 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 1 * 72157053531745959319321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F02LogP0 * (q11EdgeS005G025082F02LogY ^ 2)) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39153266202753668889 : Int) * 72157053531745959319321 = (39153266202753668889 : Int) * 72157053531745959319321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F02LogP0 * (q11EdgeS005G025082F02LogY ^ 2)) = q11EdgeS005G025082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 0 q11EdgeS005G025082F02LogP0 q11EdgeS005G025082F02LogP1 q11EdgeS005G025082F02LogP0_exact hBridge19
theorem q11EdgeS005G025082F02LogP2_exact : (q11EdgeS005G025082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F02LogP2 := by
  have hBridge1 : q11EdgeS005G025082F02LogP2 = N3.frac (1532978254343692702082933195950246494321) (5206640374383252021033943894450983849643901041) := by simp only [q11EdgeS005G025082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F02LogP1 = N3.frac (39153266202753668889) (72157053531745959319321) := by simp only [q11EdgeS005G025082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge10 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge9.trans hBridge8
  have hInt11 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5206640374383252021033943894450983849643901041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39153266202753668889 : Int) * (39153266202753668889 : Int) * (5206640374383252021033943894450983849643901041 : Int) = (1532978254343692702082933195950246494321 : Int) * 72157053531745959319321 * 72157053531745959319321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F02LogP1 * (q11EdgeS005G025082F02LogY ^ 2)) = N3.frac (1532978254343692702082933195950246494321) (5206640374383252021033943894450983849643901041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5206640374383252021033943894450983849643901041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5206640374383252021033943894450983849643901041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1532978254343692702082933195950246494321 : Int) * 5206640374383252021033943894450983849643901041 = (1532978254343692702082933195950246494321 : Int) * 5206640374383252021033943894450983849643901041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F02LogP1 * (q11EdgeS005G025082F02LogY ^ 2)) = q11EdgeS005G025082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 1 q11EdgeS005G025082F02LogP1 q11EdgeS005G025082F02LogP2 q11EdgeS005G025082F02LogP1_exact hBridge19
theorem q11EdgeS005G025082F02LogP3_exact : (q11EdgeS005G025082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F02LogP3 := by
  have hBridge1 : q11EdgeS005G025082F02LogP3 = N3.frac (60021105675351221182150133604958881587320435813493052879369) (375695828214922139101234394842743133856512182484582754399783443313161) := by simp only [q11EdgeS005G025082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F02LogP2 = N3.frac (1532978254343692702082933195950246494321) (5206640374383252021033943894450983849643901041) := by simp only [q11EdgeS005G025082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge10 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge9.trans hBridge8
  have hInt11 : (5206640374383252021033943894450983849643901041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (375695828214922139101234394842743133856512182484582754399783443313161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1532978254343692702082933195950246494321 : Int) * (39153266202753668889 : Int) * (375695828214922139101234394842743133856512182484582754399783443313161 : Int) = (60021105675351221182150133604958881587320435813493052879369 : Int) * 5206640374383252021033943894450983849643901041 * 72157053531745959319321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F02LogP2 * (q11EdgeS005G025082F02LogY ^ 2)) = N3.frac (60021105675351221182150133604958881587320435813493052879369) (375695828214922139101234394842743133856512182484582754399783443313161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375695828214922139101234394842743133856512182484582754399783443313161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (375695828214922139101234394842743133856512182484582754399783443313161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60021105675351221182150133604958881587320435813493052879369 : Int) * 375695828214922139101234394842743133856512182484582754399783443313161 = (60021105675351221182150133604958881587320435813493052879369 : Int) * 375695828214922139101234394842743133856512182484582754399783443313161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F02LogP2 * (q11EdgeS005G025082F02LogY ^ 2)) = q11EdgeS005G025082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 2 q11EdgeS005G025082F02LogP2 q11EdgeS005G025082F02LogP3 q11EdgeS005G025082F02LogP2_exact hBridge19
theorem q11EdgeS005G025082F02LogP4_exact : (q11EdgeS005G025082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F02LogP4 := by
  have hBridge1 : q11EdgeS005G025082F02LogP4 = N3.frac (2350022328290635392821398861317965355877804256456946272210148171159350285251041) (27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681) := by simp only [q11EdgeS005G025082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F02LogP3 = N3.frac (60021105675351221182150133604958881587320435813493052879369) (375695828214922139101234394842743133856512182484582754399783443313161) := by simp only [q11EdgeS005G025082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge10 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge9.trans hBridge8
  have hInt11 : (375695828214922139101234394842743133856512182484582754399783443313161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (60021105675351221182150133604958881587320435813493052879369 : Int) * (39153266202753668889 : Int) * (27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681 : Int) = (2350022328290635392821398861317965355877804256456946272210148171159350285251041 : Int) * 375695828214922139101234394842743133856512182484582754399783443313161 * 72157053531745959319321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F02LogP3 * (q11EdgeS005G025082F02LogY ^ 2)) = N3.frac (2350022328290635392821398861317965355877804256456946272210148171159350285251041) (27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2350022328290635392821398861317965355877804256456946272210148171159350285251041 : Int) * 27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681 = (2350022328290635392821398861317965355877804256456946272210148171159350285251041 : Int) * 27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F02LogP3 * (q11EdgeS005G025082F02LogY ^ 2)) = q11EdgeS005G025082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 3 q11EdgeS005G025082F02LogP3 q11EdgeS005G025082F02LogP4 q11EdgeS005G025082F02LogP3_exact hBridge19
theorem q11EdgeS005G025082F02LogP5_exact : (q11EdgeS005G025082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F02LogP5 := by
  have hBridge1 : q11EdgeS005G025082F02LogP5 = N3.frac (92011049801978221876147065904813760398932711461812409101578864004574814626481692042063267156563449) (1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601) := by simp only [q11EdgeS005G025082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F02LogP4 = N3.frac (2350022328290635392821398861317965355877804256456946272210148171159350285251041) (27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681) := by simp only [q11EdgeS005G025082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge10 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge9.trans hBridge8
  have hInt11 : (27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2350022328290635392821398861317965355877804256456946272210148171159350285251041 : Int) * (39153266202753668889 : Int) * (1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601 : Int) = (92011049801978221876147065904813760398932711461812409101578864004574814626481692042063267156563449 : Int) * 27109103988157770768411741122225176724454814045461728608753943184004020049105182168600883681 * 72157053531745959319321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F02LogP4 * (q11EdgeS005G025082F02LogY ^ 2)) = N3.frac (92011049801978221876147065904813760398932711461812409101578864004574814626481692042063267156563449) (1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (92011049801978221876147065904813760398932711461812409101578864004574814626481692042063267156563449 : Int) * 1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601 = (92011049801978221876147065904813760398932711461812409101578864004574814626481692042063267156563449 : Int) * 1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F02LogP4 * (q11EdgeS005G025082F02LogY ^ 2)) = q11EdgeS005G025082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 4 q11EdgeS005G025082F02LogP4 q11EdgeS005G025082F02LogP5 q11EdgeS005G025082F02LogP4_exact hBridge19
theorem q11EdgeS005G025082F02LogP6_exact : (q11EdgeS005G025082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F02LogP6 := by
  have hBridge1 : q11EdgeS005G025082F02LogP6 = N3.frac (3602533126491678573003386541956002408893148935101773624374226645161873893475650878659209487126954294025848061665838161) (141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921) := by simp only [q11EdgeS005G025082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082F02LogP5 = N3.frac (92011049801978221876147065904813760398932711461812409101578864004574814626481692042063267156563449) (1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601) := by simp only [q11EdgeS005G025082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge10 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge9.trans hBridge8
  have hInt11 : (1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (92011049801978221876147065904813760398932711461812409101578864004574814626481692042063267156563449 : Int) * (39153266202753668889 : Int) * (141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921 : Int) = (3602533126491678573003386541956002408893148935101773624374226645161873893475650878659209487126954294025848061665838161 : Int) * 1956113067671168144168321385132477264278220811363295864293826694957652781381994224640398769829444549460597856900601 * 72157053531745959319321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082F02LogP5 * (q11EdgeS005G025082F02LogY ^ 2)) = N3.frac (3602533126491678573003386541956002408893148935101773624374226645161873893475650878659209487126954294025848061665838161) (141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3602533126491678573003386541956002408893148935101773624374226645161873893475650878659209487126954294025848061665838161 : Int) * 141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921 = (3602533126491678573003386541956002408893148935101773624374226645161873893475650878659209487126954294025848061665838161 : Int) * 141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082F02LogP5 * (q11EdgeS005G025082F02LogY ^ 2)) = q11EdgeS005G025082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02LogY ^ 2) 5 q11EdgeS005G025082F02LogP5 q11EdgeS005G025082F02LogP6 q11EdgeS005G025082F02LogP5_exact hBridge19
def q11EdgeS005G025082F02LogPositive : QI := ⟨((558784193985 : Rat) / 274877906944), ((1117568387971 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082F02LogPositive_exact : logPos q11EdgeS005G025082F02LogArgument q11EdgeS005G025082F02LogK = q11EdgeS005G025082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082F02LogArgument q11EdgeS005G025082F02LogK q11EdgeS005G025082F02LogDown q11EdgeS005G025082F02LogUp q11EdgeS005G025082F02LogY q11EdgeS005G025082F02LogH0 q11EdgeS005G025082F02LogP6 q11EdgeS005G025082F02LogPositive
    q11EdgeS005G025082F02LogDown_exact q11EdgeS005G025082F02LogUp_exact q11EdgeS005G025082F02LogY_exact q11EdgeS005G025082F02LogH0_exact q11EdgeS005G025082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F02LogDown = N3.frac (131181696389) (137438953472) := by simp only [q11EdgeS005G025082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F02LogUp = N3.frac (1049453571113) (1099511627776) := by simp only [q11EdgeS005G025082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F02LogY = N3.frac (-6257257083) (268620649861) := by simp only [q11EdgeS005G025082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082F02LogH0 = N3.frac (9782334931120967546571791051976100366155434464602302781345337809291891535468147884925696569837830703501879907862876) (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005) := by simp only [q11EdgeS005G025082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F02LogP6 = N3.frac (3602533126491678573003386541956002408893148935101773624374226645161873893475650878659209487126954294025848061665838161) (141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921) := by simp only [q11EdgeS005G025082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (131181696389 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (268620649861 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-6257257083 : Int) * 1 < (0 : Int) * 268620649861 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G025082F02LogY) = N3.frac (6257257083) (268620649861) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6257257083) (268620649861))
  have hInt18 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-6257257083 : Int) * (9782334931120967546571791051976100366155434464602302781345337809291891535468147884925696569837830703501879907862876 : Int) * (2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 : Int) = (-61210584536034991310599471927973475162844985782575071856683715276219391524775814073842783790326570330842010957290368243750708 : Int) * 268620649861 * 9780565338355840720841606925662386321391104056816479321469133474788263906909971123201993849147222747302989284503005 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0) = N3.frac (-61210584536034991310599471927973475162844985782575071856683715276219391524775814073842783790326570330842010957290368243750708) (2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-61210584536034991310599471927973475162844985782575071856683715276219391524775814073842783790326570330842010957290368243750708 : Int) * (2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 : Int) = (-122421169072069982621198943855946950325689971565150143713367430552438783049551628147685567580653140661684021914580736487501416 : Int) * 1 * 2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) = N3.frac (-122421169072069982621198943855946950325689971565150143713367430552438783049551628147685567580653140661684021914580736487501416) (2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37915094317080911731095746199881569341672139442444338972251817556349843628485429125964948491888409249069873496169393223633405225089863822321270792981 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6257257083 : Int) * (3602533126491678573003386541956002408893148935101773624374226645161873893475650878659209487126954294025848061665838161 : Int) * (37915094317080911731095746199881569341672139442444338972251817556349843628485429125964948491888409249069873496169393223633405225089863822321270792981 : Int) = (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363 : Int) * 268620649861 * 141147355338096286056530389460896969301268603792451082593250064865867916874004547198629668093268083127764514943019685198115414684715811921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) = N3.frac (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363) (37915094317080911731095746199881569341672139442444338972251817556349843628485429125964948491888409249069873496169393223633405225089863822321270792981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (268620649861 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-6257257083 : Int) * (-6257257083 : Int) * (72157053531745959319321 : Int) = (39153266202753668889 : Int) * 268620649861 * 268620649861 := by decide +kernel
  have hBridge37 : (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) = N3.frac (39153266202753668889) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G025082F02LogY ^ 2) = (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogY) := pow_two q11EdgeS005G025082F02LogY
  have hBridge39 : (q11EdgeS005G025082F02LogY ^ 2) = N3.frac (39153266202753668889) (72157053531745959319321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 72157053531745959319321 - (39153266202753668889 : Int) * 1) * (72157053531745959319321 : Int) = (72117900265543205650432 : Int) * 1 * 72157053531745959319321 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2)) = N3.frac (72117900265543205650432) (72157053531745959319321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (37915094317080911731095746199881569341672139442444338972251817556349843628485429125964948491888409249069873496169393223633405225089863822321270792981 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (72157053531745959319321 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (37894521140818301915093645874271291684245594173155930762976632691890232306167834711167339969306819356610128067114597424569054075785953265826138161152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (72117900265543205650432 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363 : Int) * 72157053531745959319321 * (37894521140818301915093645874271291684245594173155930762976632691890232306167834711167339969306819356610128067114597424569054075785953265826138161152 : Int) = (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363 : Int) * 37915094317080911731095746199881569341672139442444338972251817556349843628485429125964948491888409249069873496169393223633405225089863822321270792981 * (72117900265543205650432 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))) = N3.frac (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363) (37894521140818301915093645874271291684245594173155930762976632691890232306167834711167339969306819356610128067114597424569054075785953265826138161152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (37894521140818301915093645874271291684245594173155930762976632691890232306167834711167339969306819356610128067114597424569054075785953265826138161152 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (18947260570409150957546822937135645842122797086577965381488316345945116153083917355583669984653409678305064033557298712284527037892976632913069080576 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363 : Int) * (18947260570409150957546822937135645842122797086577965381488316345945116153083917355583669984653409678305064033557298712284527037892976632913069080576 : Int) = (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363 : Int) * 1 * 37894521140818301915093645874271291684245594173155930762976632691890232306167834711167339969306819356610128067114597424569054075785953265826138161152 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2)))) = N3.frac (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363) (18947260570409150957546822937135645842122797086577965381488316345945116153083917355583669984653409678305064033557298712284527037892976632913069080576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G025082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G025082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G025082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G025082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1049453571113 : Int) * 137438953472 - (131181696389 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G025082F02LogUp - q11EdgeS005G025082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1049453571112 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (131181696389 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (1049453571112 : Int) = (1 : Int) * 1099511627776 * (131181696389 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F02LogUp - q11EdgeS005G025082F02LogDown) / q11EdgeS005G025082F02LogDown) = N3.frac (1) (1049453571112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (18947260570409150957546822937135645842122797086577965381488316345945116153083917355583669984653409678305064033557298712284527037892976632913069080576 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-122421169072069982621198943855946950325689971565150143713367430552438783049551628147685567580653140661684021914580736487501416 : Int) * 18947260570409150957546822937135645842122797086577965381488316345945116153083917355583669984653409678305064033557298712284527037892976632913069080576 - (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363 : Int) * 2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305) * (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 : Int) = (-4414378830765372737386884041872854953101403740067773978394196628201523421370780540567156656515210859688333651168690440022775066365974953918645227671 : Int) * 2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 * 18947260570409150957546822937135645842122797086577965381488316345945116153083917355583669984653409678305064033557298712284527037892976632913069080576 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))))) = N3.frac (-4414378830765372737386884041872854953101403740067773978394196628201523421370780540567156656515210859688333651168690440022775066365974953918645227671) (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G025082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4414378830765372737386884041872854953101403740067773978394196628201523421370780540567156656515210859688333651168690440022775066365974953918645227671 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880) * (9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 : Int) = (18366262896055268191281838962443138308819456647448721078648628043400931179750152292218179468036977730910981934057730370365675880680646966680762225555476858233772313 : Int) * 94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))))) + ((q11EdgeS005G025082F02LogK : Rat) * L2.lo)) = N3.frac (18366262896055268191281838962443138308819456647448721078648628043400931179750152292218179468036977730910981934057730370365675880680646966680762225555476858233772313) (9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (18947260570409150957546822937135645842122797086577965381488316345945116153083917355583669984653409678305064033557298712284527037892976632913069080576 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-122421169072069982621198943855946950325689971565150143713367430552438783049551628147685567580653140661684021914580736487501416 : Int) * 18947260570409150957546822937135645842122797086577965381488316345945116153083917355583669984653409678305064033557298712284527037892976632913069080576 + (22541975922482190691484773022641072747411718364339480336978211118086463101503303948525512106505932076510502368940386612048944363 : Int) * 2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305) * (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 : Int) = (-4414378830765372737161464282648033046186556009841363250920079444558128618000998429386292025500177820203078530103631119257670042676571087798155784041 : Int) * 2627261817197117283697479139218948531536115577286316142147106963250172510050127251535263682928851775043850766671116619507332305 * 18947260570409150957546822937135645842122797086577965381488316345945116153083917355583669984653409678305064033557298712284527037892976632913069080576 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))))) = N3.frac (-4414378830765372737161464282648033046186556009841363250920079444558128618000998429386292025500177820203078530103631119257670042676571087798155784041) (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1049453571112 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4414378830765372737161464282648033046186556009841363250920079444558128618000998429386292025500177820203078530103631119257670042676571087798155784041 : Int) * 1049453571112 + (1 : Int) * 94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880) * (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 : Int) = (-4414378830675100708498335089696376831301855090429724522541512338487418924975611511010103802572319233731751075154472015187614261327882544740721405801 : Int) * 94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 * 1049453571112 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))))) + ((q11EdgeS005G025082F02LogUp - q11EdgeS005G025082F02LogDown) / q11EdgeS005G025082F02LogDown)) = N3.frac (-4414378830675100708498335089696376831301855090429724522541512338487418924975611511010103802572319233731751075154472015187614261327882544740721405801) (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G025082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4414378830675100708498335089696376831301855090429724522541512338487418924975611511010103802572319233731751075154472015187614261327882544740721405801 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880) * (9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 : Int) = (18366262896063877202853032453495061620640702889370630806077495979155018053483433787765114511013276099964854769768639219129116658034072172852007011573695342110353127 : Int) * 94736302852045754787734114685678229210613985432889826907441581729725580765419586777918349923267048391525320167786493561422635189464883164565345402880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))))) + ((q11EdgeS005G025082F02LogUp - q11EdgeS005G025082F02LogDown) / q11EdgeS005G025082F02LogDown)) + ((q11EdgeS005G025082F02LogK : Rat) * L2.hi)) = N3.frac (18366262896063877202853032453495061620640702889370630806077495979155018053483433787765114511013276099964854769768639219129116658034072172852007011573695342110353127) (9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2235136775940 : Int) * 9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 ≤ (18366262896055268191281838962443138308819456647448721078648628043400931179750152292218179468036977730910981934057730370365675880680646966680762225555476858233772313 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (18366262896055268191281838962443138308819456647448721078648628043400931179750152292218179468036977730910981934057730370365675880680646966680762225555476858233772313 : Int) * 1099511627776 < ((2235136775940 : Int)+1) * 9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))))) + ((q11EdgeS005G025082F02LogK : Rat) * L2.lo))) = N3.frac (2235136775940) 1099511627776 := root129_rdn_cert (2235136775940 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2235136775942 : Int)-1) * 9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 < (18366262896063877202853032453495061620640702889370630806077495979155018053483433787765114511013276099964854769768639219129116658034072172852007011573695342110353127 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (18366262896063877202853032453495061620640702889370630806077495979155018053483433787765114511013276099964854769768639219129116658034072172852007011573695342110353127 : Int) * 1099511627776 ≤ (2235136775942 : Int) * 9034757886128020743153964489524672432958029311455710116142423794720228268186529805938563339544968451645404831675195079939139861055839840370688000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))))) + ((q11EdgeS005G025082F02LogUp - q11EdgeS005G025082F02LogDown) / q11EdgeS005G025082F02LogDown)) + ((q11EdgeS005G025082F02LogK : Rat) * L2.hi))) = N3.frac (2235136775942) 1099511627776 := root129_rup_cert (2235136775942 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G025082F02LogPositive.lo = N3.frac (558784193985) (274877906944) := by simp only [q11EdgeS005G025082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G025082F02LogPositive.hi = N3.frac (1117568387971) (549755813888) := by simp only [q11EdgeS005G025082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2235136775940 : Int) * 274877906944 = (558784193985 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))))) + ((q11EdgeS005G025082F02LogK : Rat) * L2.lo))) = q11EdgeS005G025082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2235136775942 : Int) * 549755813888 = (1117568387971 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G025082F02LogY * q11EdgeS005G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G025082F02LogY) * q11EdgeS005G025082F02LogP6) / ((1 : Rat) - (q11EdgeS005G025082F02LogY ^ 2))))) + ((q11EdgeS005G025082F02LogUp - q11EdgeS005G025082F02LogDown) / q11EdgeS005G025082F02LogDown)) + ((q11EdgeS005G025082F02LogK : Rat) * L2.hi))) = q11EdgeS005G025082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G025082F02LogValue : QI := ⟨((558784193985 : Rat) / 274877906944), ((1117568387971 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082F02LogValue_exact : logI q11EdgeS005G025082F02LogArgument = q11EdgeS005G025082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082F02LogArgument q11EdgeS005G025082F02LogK q11EdgeS005G025082F02LogPositive q11EdgeS005G025082F02LogValue q11EdgeS005G025082F02LogK_exact q11EdgeS005G025082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F02LogArgument = N3.frac (12953516215818371359973414614104743540055227561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (12953516215818371359973414614104743540055227561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F02LogPositive.lo = N3.frac (558784193985) (274877906944) := by simp only [q11EdgeS005G025082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082F02LogPositive.hi = N3.frac (1117568387971) (549755813888) := by simp only [q11EdgeS005G025082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082F02LogValue.lo = N3.frac (558784193985) (274877906944) := by simp only [q11EdgeS005G025082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082F02LogValue.hi = N3.frac (1117568387971) (549755813888) := by simp only [q11EdgeS005G025082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (558784193985 : Int) * 274877906944 = (558784193985 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082F02LogPositive.lo = q11EdgeS005G025082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1117568387971 : Int) * 549755813888 = (1117568387971 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082F02LogPositive.hi = q11EdgeS005G025082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082F02AtanMagnitude : Rat := ((109565768472394204845581 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082F02AtanReduced : Rat := ((30803548413650000000000 : Rat) / 109565768472394204845581)
def q11EdgeS005G025082F02AtanRatio : Rat := ((13648425182205795154419 : Rat) / 469066622303226819382324)
def q11EdgeS005G025082F02AtanDown : Rat := ((15996237501 : Rat) / 549755813888)
def q11EdgeS005G025082F02AtanUp : Rat := ((31992475003 : Rat) / 1099511627776)
def q11EdgeS005G025082F02AtanIndex : Nat := 1
theorem q11EdgeS005G025082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082F02AtanArgument = q11EdgeS005G025082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082F02AtanArgument = N3.frac (109565768472394204845581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 30803548413650000000000 ≤ (109565768472394204845581 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G025082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082F02AtanMagnitude = N3.frac (109565768472394204845581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (109565768472394204845581 : Int) * 30803548413650000000000 = (109565768472394204845581 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082F02AtanArgument = q11EdgeS005G025082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082F02AtanMagnitude = q11EdgeS005G025082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G025082F02AtanMagnitude = N3.frac (109565768472394204845581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 30803548413650000000000 < (109565768472394204845581 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 30803548413650000000000 * (109565768472394204845581 : Int) = (30803548413650000000000 : Int) * 1 * (109565768472394204845581 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G025082F02AtanMagnitude) = N3.frac (30803548413650000000000) (109565768472394204845581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G025082F02AtanReduced = N3.frac (30803548413650000000000) (109565768472394204845581) := by simp only [q11EdgeS005G025082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (30803548413650000000000 : Int) * 109565768472394204845581 = (30803548413650000000000 : Int) * 109565768472394204845581 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G025082F02AtanMagnitude) = q11EdgeS005G025082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G025082F02AtanIndex_exact : atIdx q11EdgeS005G025082F02AtanReduced = q11EdgeS005G025082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G025082F02AtanReduced = N3.frac (30803548413650000000000) (109565768472394204845581) := by simp only [q11EdgeS005G025082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (109565768472394204845581 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 109565768472394204845581 ≤ (30803548413650000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (109565768472394204845581 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (30803548413650000000000 : Int) * 8 < (3 : Int) * 109565768472394204845581 := by decide +kernel
  have hBridge25 : q11EdgeS005G025082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G025082F02AtanIndex]
theorem q11EdgeS005G025082F02AtanRatio_exact : (q11EdgeS005G025082F02AtanReduced - (q11EdgeS005G025082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082F02AtanReduced * ((q11EdgeS005G025082F02AtanIndex : Rat) / 4)) = q11EdgeS005G025082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G025082F02AtanReduced = N3.frac (30803548413650000000000) (109565768472394204845581) := by simp only [q11EdgeS005G025082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G025082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G025082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G025082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (438263073889576819382324 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((30803548413650000000000 : Int) * 4 - (1 : Int) * 109565768472394204845581) * (438263073889576819382324 : Int) = (13648425182205795154419 : Int) * 109565768472394204845581 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082F02AtanReduced - ((q11EdgeS005G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (13648425182205795154419) (438263073889576819382324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30803548413650000000000 : Int) * (1 : Int) * (109565768472394204845581 : Int) = (7700887103412500000000 : Int) * 109565768472394204845581 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082F02AtanReduced * ((q11EdgeS005G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (7700887103412500000000) (109565768472394204845581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 109565768472394204845581 + (7700887103412500000000 : Int) * 1) * (109565768472394204845581 : Int) = (117266655575806704845581 : Int) * 1 * 109565768472394204845581 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082F02AtanReduced * ((q11EdgeS005G025082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (117266655575806704845581) (109565768472394204845581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (438263073889576819382324 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (109565768472394204845581 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (469066622303226819382324 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (117266655575806704845581 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (13648425182205795154419 : Int) * 109565768472394204845581 * (469066622303226819382324 : Int) = (13648425182205795154419 : Int) * 438263073889576819382324 * (117266655575806704845581 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082F02AtanReduced - ((q11EdgeS005G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F02AtanReduced * ((q11EdgeS005G025082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13648425182205795154419) (469066622303226819382324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082F02AtanRatio = N3.frac (13648425182205795154419) (469066622303226819382324) := by simp only [q11EdgeS005G025082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (469066622303226819382324 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (469066622303226819382324 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (13648425182205795154419 : Int) * 469066622303226819382324 = (13648425182205795154419 : Int) * 469066622303226819382324 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082F02AtanReduced - ((q11EdgeS005G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082F02AtanReduced * ((q11EdgeS005G025082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082F02AtanDown_exact : rdn q11EdgeS005G025082F02AtanRatio = q11EdgeS005G025082F02AtanDown := by
  have hBridge1 : q11EdgeS005G025082F02AtanRatio = N3.frac (13648425182205795154419) (469066622303226819382324) := by simp only [q11EdgeS005G025082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (469066622303226819382324 : Nat) := by decide +kernel
  have hInt3 : (31992475002 : Int) * 469066622303226819382324 ≤ (13648425182205795154419 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (13648425182205795154419 : Int) * 1099511627776 < ((31992475002 : Int)+1) * 469066622303226819382324 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082F02AtanRatio) = N3.frac (31992475002) 1099511627776 := root129_rdn_cert (31992475002 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (31992475002 : Int) * 549755813888 = (15996237501 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082F02AtanRatio) = q11EdgeS005G025082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082F02AtanUp_exact : rup q11EdgeS005G025082F02AtanRatio = q11EdgeS005G025082F02AtanUp := by
  have hBridge1 : q11EdgeS005G025082F02AtanRatio = N3.frac (13648425182205795154419) (469066622303226819382324) := by simp only [q11EdgeS005G025082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (469066622303226819382324 : Nat) := by decide +kernel
  have hInt3 : ((31992475003 : Int)-1) * 469066622303226819382324 < (13648425182205795154419 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (13648425182205795154419 : Int) * 1099511627776 ≤ (31992475003 : Int) * 469066622303226819382324 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082F02AtanRatio) = N3.frac (31992475003) 1099511627776 := root129_rup_cert (31992475003 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082F02AtanUp = N3.frac (31992475003) (1099511627776) := by simp only [q11EdgeS005G025082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (31992475003 : Int) * 1099511627776 = (31992475003 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082F02AtanRatio) = q11EdgeS005G025082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082F02AtanH0 : Rat := ((970591582346220814883173360174600141896655576112656607754678173240236571359853131929420736359174524480643589030354437733 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G025082F02AtanH1 : Rat := ((3210693440441754658885263797835303151848135886438725567718262611044030685503644869729816680800521 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G025082F02AtanH2 : Rat := ((2124453204096447860172420688270952092475780281541423008608479507459993813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G025082F02AtanH3 : Rat := ((1004121191225425716499118793857796368761954562871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G025082F02AtanH4 : Rat := ((3322243087412534641916975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G025082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082F02AtanP1 : Rat := ((255879614188398725001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G025082F02AtanP2 : Rat := ((65474376957203782098190138810002422450001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G025082F02AtanP3 : Rat := ((16753558315035087421597049306743889937046853954915567071175001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G025082F02AtanP4 : Rat := ((4286894037934017591677020598956050794524313104884870145067716955145884007344900001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G025082F02AtanP5 : Rat := ((1096928792493103149788683085968378390501007872215655708415676538570191896643620630061295293448243625001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G025082F02AtanP6 : Rat := ((280681716215281317552699543112082494742635723127413680157193332614897700006550695254081134011441633507427877347014767350001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G025082F02AtanH6_exact : hsum (-q11EdgeS005G025082F02AtanDown ^ 2) 6 0 = q11EdgeS005G025082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge8 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (-255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082F02AtanH5_exact : hsum (-q11EdgeS005G025082F02AtanDown ^ 2) 5 1 = q11EdgeS005G025082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge8 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (-255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-255879614188398725001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH6)) = q11EdgeS005G025082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F02AtanDown ^ 2) 5 0 q11EdgeS005G025082F02AtanH6 q11EdgeS005G025082F02AtanH5 q11EdgeS005G025082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b97e2c73b56a2c66 : q11EdgeS005G025082F02AtanH4 = N3.frac (3322243087412534641916975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanH4_exact : hsum (-q11EdgeS005G025082F02AtanDown ^ 2) 4 2 = q11EdgeS005G025082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge8 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (-255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F02AtanH4 = N3.frac (3322243087412534641916975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b97e2c73b56a2c66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-255879614188398725001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-255879614188398725001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH5) = N3.frac (-255879614188398725001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-255879614188398725001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322243087412534641916975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH5)) = N3.frac (3322243087412534641916975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322243087412534641916975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322243087412534641916975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH5)) = q11EdgeS005G025082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F02AtanDown ^ 2) 4 1 q11EdgeS005G025082F02AtanH5 q11EdgeS005G025082F02AtanH4 q11EdgeS005G025082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_799282936676f48f : q11EdgeS005G025082F02AtanH3 = N3.frac (1004121191225425716499118793857796368761954562871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanH3_exact : hsum (-q11EdgeS005G025082F02AtanDown ^ 2) 3 3 = q11EdgeS005G025082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge8 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (-255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F02AtanH3 = N3.frac (1004121191225425716499118793857796368761954562871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_799282936676f48f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F02AtanH4 = N3.frac (3322243087412534641916975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b97e2c73b56a2c66
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-255879614188398725001 : Int) * (3322243087412534641916975 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-94454919938577109416361233521172464499865775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH4) = N3.frac (-94454919938577109416361233521172464499865775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-94454919938577109416361233521172464499865775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004121191225425716499118793857796368761954562871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH4)) = N3.frac (1004121191225425716499118793857796368761954562871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004121191225425716499118793857796368761954562871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004121191225425716499118793857796368761954562871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH4)) = q11EdgeS005G025082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F02AtanDown ^ 2) 3 2 q11EdgeS005G025082F02AtanH4 q11EdgeS005G025082F02AtanH3 q11EdgeS005G025082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_76c7375e1bbd7bf9 : q11EdgeS005G025082F02AtanH2 = N3.frac (2124453204096447860172420688270952092475780281541423008608479507459993813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanH2_exact : hsum (-q11EdgeS005G025082F02AtanDown ^ 2) 2 4 = q11EdgeS005G025082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge8 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (-255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F02AtanH2 = N3.frac (2124453204096447860172420688270952092475780281541423008608479507459993813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_76c7375e1bbd7bf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F02AtanH3 = N3.frac (1004121191225425716499118793857796368761954562871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_799282936676f48f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-255879614188398725001 : Int) * (1004121191225425716499118793857796368761954562871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-256934143009157271496823462074349375832256377411210076315590694037871 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH3) = N3.frac (-256934143009157271496823462074349375832256377411210076315590694037871) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-256934143009157271496823462074349375832256377411210076315590694037871 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124453204096447860172420688270952092475780281541423008608479507459993813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH3)) = N3.frac (2124453204096447860172420688270952092475780281541423008608479507459993813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124453204096447860172420688270952092475780281541423008608479507459993813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124453204096447860172420688270952092475780281541423008608479507459993813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH3)) = q11EdgeS005G025082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F02AtanDown ^ 2) 2 3 q11EdgeS005G025082F02AtanH3 q11EdgeS005G025082F02AtanH2 q11EdgeS005G025082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2fc7b7135b78214e : q11EdgeS005G025082F02AtanH1 = N3.frac (3210693440441754658885263797835303151848135886438725567718262611044030685503644869729816680800521) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanH1_exact : hsum (-q11EdgeS005G025082F02AtanDown ^ 2) 1 5 = q11EdgeS005G025082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge8 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (-255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F02AtanH1 = N3.frac (3210693440441754658885263797835303151848135886438725567718262611044030685503644869729816680800521) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2fc7b7135b78214e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F02AtanH2 = N3.frac (2124453204096447860172420688270952092475780281541423008608479507459993813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_76c7375e1bbd7bf9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-255879614188398725001 : Int) * (2124453204096447860172420688270952092475780281541423008608479507459993813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-543604266225506572208104986249944334529237212236420694968477323284816323715527484384548418813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH2) = N3.frac (-543604266225506572208104986249944334529237212236420694968477323284816323715527484384548418813) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-543604266225506572208104986249944334529237212236420694968477323284816323715527484384548418813 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210693440441754658885263797835303151848135886438725567718262611044030685503644869729816680800521 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH2)) = N3.frac (3210693440441754658885263797835303151848135886438725567718262611044030685503644869729816680800521) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210693440441754658885263797835303151848135886438725567718262611044030685503644869729816680800521 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210693440441754658885263797835303151848135886438725567718262611044030685503644869729816680800521 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH2)) = q11EdgeS005G025082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F02AtanDown ^ 2) 1 4 q11EdgeS005G025082F02AtanH2 q11EdgeS005G025082F02AtanH1 q11EdgeS005G025082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ffa8b993be8a61c2 : q11EdgeS005G025082F02AtanH0 = N3.frac (970591582346220814883173360174600141896655576112656607754678173240236571359853131929420736359174524480643589030354437733) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanH0_exact : hsum (-q11EdgeS005G025082F02AtanDown ^ 2) 0 6 = q11EdgeS005G025082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge8 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (-255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082F02AtanH0 = N3.frac (970591582346220814883173360174600141896655576112656607754678173240236571359853131929420736359174524480643589030354437733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ffa8b993be8a61c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082F02AtanH1 = N3.frac (3210693440441754658885263797835303151848135886438725567718262611044030685503644869729816680800521) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2fc7b7135b78214e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-255879614188398725001 : Int) * (3210693440441754658885263797835303151848135886438725567718262611044030685503644869729816680800521 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-273850332939152907382187892938502260509199511611998143567776240378013089838137535826784161189796908831724650805508507 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH1) = N3.frac (-273850332939152907382187892938502260509199511611998143567776240378013089838137535826784161189796908831724650805508507) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-273850332939152907382187892938502260509199511611998143567776240378013089838137535826784161189796908831724650805508507 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970591582346220814883173360174600141896655576112656607754678173240236571359853131929420736359174524480643589030354437733 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH1)) = N3.frac (970591582346220814883173360174600141896655576112656607754678173240236571359853131929420736359174524480643589030354437733) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970591582346220814883173360174600141896655576112656607754678173240236571359853131929420736359174524480643589030354437733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970591582346220814883173360174600141896655576112656607754678173240236571359853131929420736359174524480643589030354437733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082F02AtanDown ^ 2)) * q11EdgeS005G025082F02AtanH1)) = q11EdgeS005G025082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082F02AtanDown ^ 2) 0 5 q11EdgeS005G025082F02AtanH1 q11EdgeS005G025082F02AtanH0 q11EdgeS005G025082F02AtanH1_exact hBridge33
theorem q11EdgeS005G025082F02AtanP0_exact : (q11EdgeS005G025082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G025082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_312deca1227c8dd5 : q11EdgeS005G025082F02AtanP1 = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanP1_exact : (q11EdgeS005G025082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G025082F02AtanP1 = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_312deca1227c8dd5
  have hBridge2 : q11EdgeS005G025082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge10 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (255879614188398725001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F02AtanP0 * (q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255879614188398725001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (255879614188398725001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F02AtanP0 * (q11EdgeS005G025082F02AtanDown ^ 2)) = q11EdgeS005G025082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02AtanDown ^ 2) 0 q11EdgeS005G025082F02AtanP0 q11EdgeS005G025082F02AtanP1 q11EdgeS005G025082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2be748669d2babf2 : q11EdgeS005G025082F02AtanP2 = N3.frac (65474376957203782098190138810002422450001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanP2_exact : (q11EdgeS005G025082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G025082F02AtanP2 = N3.frac (65474376957203782098190138810002422450001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2be748669d2babf2
  have hBridge2 : q11EdgeS005G025082F02AtanP1 = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_312deca1227c8dd5
  have hBridge3 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge10 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255879614188398725001 : Int) * (255879614188398725001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (65474376957203782098190138810002422450001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F02AtanP1 * (q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (65474376957203782098190138810002422450001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65474376957203782098190138810002422450001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (65474376957203782098190138810002422450001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F02AtanP1 * (q11EdgeS005G025082F02AtanDown ^ 2)) = q11EdgeS005G025082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02AtanDown ^ 2) 1 q11EdgeS005G025082F02AtanP1 q11EdgeS005G025082F02AtanP2 q11EdgeS005G025082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe1f15363838409e : q11EdgeS005G025082F02AtanP3 = N3.frac (16753558315035087421597049306743889937046853954915567071175001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanP3_exact : (q11EdgeS005G025082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G025082F02AtanP3 = N3.frac (16753558315035087421597049306743889937046853954915567071175001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe1f15363838409e
  have hBridge2 : q11EdgeS005G025082F02AtanP2 = N3.frac (65474376957203782098190138810002422450001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2be748669d2babf2
  have hBridge3 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge10 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65474376957203782098190138810002422450001 : Int) * (255879614188398725001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (16753558315035087421597049306743889937046853954915567071175001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F02AtanP2 * (q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (16753558315035087421597049306743889937046853954915567071175001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16753558315035087421597049306743889937046853954915567071175001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (16753558315035087421597049306743889937046853954915567071175001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F02AtanP2 * (q11EdgeS005G025082F02AtanDown ^ 2)) = q11EdgeS005G025082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02AtanDown ^ 2) 2 q11EdgeS005G025082F02AtanP2 q11EdgeS005G025082F02AtanP3 q11EdgeS005G025082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_822b565554a75bd2 : q11EdgeS005G025082F02AtanP4 = N3.frac (4286894037934017591677020598956050794524313104884870145067716955145884007344900001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanP4_exact : (q11EdgeS005G025082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G025082F02AtanP4 = N3.frac (4286894037934017591677020598956050794524313104884870145067716955145884007344900001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_822b565554a75bd2
  have hBridge2 : q11EdgeS005G025082F02AtanP3 = N3.frac (16753558315035087421597049306743889937046853954915567071175001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe1f15363838409e
  have hBridge3 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge10 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16753558315035087421597049306743889937046853954915567071175001 : Int) * (255879614188398725001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4286894037934017591677020598956050794524313104884870145067716955145884007344900001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F02AtanP3 * (q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (4286894037934017591677020598956050794524313104884870145067716955145884007344900001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4286894037934017591677020598956050794524313104884870145067716955145884007344900001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4286894037934017591677020598956050794524313104884870145067716955145884007344900001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F02AtanP3 * (q11EdgeS005G025082F02AtanDown ^ 2)) = q11EdgeS005G025082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02AtanDown ^ 2) 3 q11EdgeS005G025082F02AtanP3 q11EdgeS005G025082F02AtanP4 q11EdgeS005G025082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01368c608ed0d6bf : q11EdgeS005G025082F02AtanP5 = N3.frac (1096928792493103149788683085968378390501007872215655708415676538570191896643620630061295293448243625001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanP5_exact : (q11EdgeS005G025082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G025082F02AtanP5 = N3.frac (1096928792493103149788683085968378390501007872215655708415676538570191896643620630061295293448243625001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01368c608ed0d6bf
  have hBridge2 : q11EdgeS005G025082F02AtanP4 = N3.frac (4286894037934017591677020598956050794524313104884870145067716955145884007344900001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_822b565554a75bd2
  have hBridge3 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge10 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4286894037934017591677020598956050794524313104884870145067716955145884007344900001 : Int) * (255879614188398725001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1096928792493103149788683085968378390501007872215655708415676538570191896643620630061295293448243625001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F02AtanP4 * (q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (1096928792493103149788683085968378390501007872215655708415676538570191896643620630061295293448243625001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1096928792493103149788683085968378390501007872215655708415676538570191896643620630061295293448243625001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1096928792493103149788683085968378390501007872215655708415676538570191896643620630061295293448243625001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F02AtanP4 * (q11EdgeS005G025082F02AtanDown ^ 2)) = q11EdgeS005G025082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02AtanDown ^ 2) 4 q11EdgeS005G025082F02AtanP4 q11EdgeS005G025082F02AtanP5 q11EdgeS005G025082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3fe7d01fd9435a85 : q11EdgeS005G025082F02AtanP6 = N3.frac (280681716215281317552699543112082494742635723127413680157193332614897700006550695254081134011441633507427877347014767350001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanP6_exact : (q11EdgeS005G025082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G025082F02AtanP6 = N3.frac (280681716215281317552699543112082494742635723127413680157193332614897700006550695254081134011441633507427877347014767350001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fe7d01fd9435a85
  have hBridge2 : q11EdgeS005G025082F02AtanP5 = N3.frac (1096928792493103149788683085968378390501007872215655708415676538570191896643620630061295293448243625001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01368c608ed0d6bf
  have hBridge3 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15996237501 : Int) * (15996237501 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (255879614188398725001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082F02AtanDown ^ 2) = (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanDown) := pow_two q11EdgeS005G025082F02AtanDown
  have hBridge10 : (q11EdgeS005G025082F02AtanDown ^ 2) = N3.frac (255879614188398725001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1096928792493103149788683085968378390501007872215655708415676538570191896643620630061295293448243625001 : Int) * (255879614188398725001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (280681716215281317552699543112082494742635723127413680157193332614897700006550695254081134011441633507427877347014767350001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082F02AtanP5 * (q11EdgeS005G025082F02AtanDown ^ 2)) = N3.frac (280681716215281317552699543112082494742635723127413680157193332614897700006550695254081134011441633507427877347014767350001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280681716215281317552699543112082494742635723127413680157193332614897700006550695254081134011441633507427877347014767350001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (280681716215281317552699543112082494742635723127413680157193332614897700006550695254081134011441633507427877347014767350001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082F02AtanP5 * (q11EdgeS005G025082F02AtanDown ^ 2)) = q11EdgeS005G025082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082F02AtanDown ^ 2) 5 q11EdgeS005G025082F02AtanP5 q11EdgeS005G025082F02AtanP6 q11EdgeS005G025082F02AtanP5_exact hBridge19
def q11EdgeS005G025082F02AtanSeries : QI := ⟨((61001059507702476867870836032173223874988552306852263404608019882412402340865126440194595794929173697970739009745231715014662307255145001443685677464863891 : Rat) / (5005 * 2 ^ 507)), ((61001059509609746340850914809033305454189342964987405414204737472774856856259566573484840227600552492574146085971371125116678546873494461634449416105704301 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G025082F02AtanShifted : QI := ⟨((54811213461317722109035131366141629867531514334292012281351406453887580360310689430659156626463508926851616466985466037390371335038916936100992672563979961515259077493283 : Rat) / (477313995361328125 * 2 ^ 507)), ((54811213461499613500519793297651148513238767824061605353417604489234232636241436624701787655909992558775696684358500885467792936358927085863475661408656212584458522820061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G025082F02AtanPositive : QI := ⟨((259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659 : Rat) / (477313995361328125 * 2 ^ 507)), ((259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G025082F02AtanValue : QI := ⟨((356442121643 : Rat) / 274877906944), ((712884243287 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dd737dc031aed88e : q11EdgeS005G025082F02AtanSeries.lo = N3.frac (61001059507702476867870836032173223874988552306852263404608019882412402340865126440194595794929173697970739009745231715014662307255145001443685677464863891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96c4eac107b342fa : q11EdgeS005G025082F02AtanSeries.hi = N3.frac (61001059509609746340850914809033305454189342964987405414204737472774856856259566573484840227600552492574146085971371125116678546873494461634449416105704301) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanSeries_exact : atser q11EdgeS005G025082F02AtanRatio = q11EdgeS005G025082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082F02AtanRatio q11EdgeS005G025082F02AtanDown q11EdgeS005G025082F02AtanUp q11EdgeS005G025082F02AtanH0 q11EdgeS005G025082F02AtanP6 q11EdgeS005G025082F02AtanSeries
    q11EdgeS005G025082F02AtanDown_exact q11EdgeS005G025082F02AtanUp_exact q11EdgeS005G025082F02AtanH0_exact q11EdgeS005G025082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F02AtanDown = N3.frac (15996237501) (549755813888) := by simp only [q11EdgeS005G025082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082F02AtanUp = N3.frac (31992475003) (1099511627776) := by simp only [q11EdgeS005G025082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082F02AtanH0 = N3.frac (970591582346220814883173360174600141896655576112656607754678173240236571359853131929420736359174524480643589030354437733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ffa8b993be8a61c2
  have hBridge7 : q11EdgeS005G025082F02AtanP6 = N3.frac (280681716215281317552699543112082494742635723127413680157193332614897700006550695254081134011441633507427877347014767350001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fe7d01fd9435a85
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (15996237501 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15996237501 : Int) * (970591582346220814883173360174600141896655576112656607754678173240236571359853131929420736359174524480643589030354437733 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (15525813467681546964660996637909118697487203193094037429700830402971646924898145234821700468155661733901113527462587884186384025233 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanH0) = N3.frac (15525813467681546964660996637909118697487203193094037429700830402971646924898145234821700468155661733901113527462587884186384025233) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15996237501 : Int) * (280681716215281317552699543112082494742635723127413680157193332614897700006550695254081134011441633507427877347014767350001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4489851394767922801101181975315060248607784897872987711670915562081592980123434177080955359170429220984215973671146011884876388587501 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanP6) = N3.frac (4489851394767922801101181975315060248607784897872987711670915562081592980123434177080955359170429220984215973671146011884876388587501) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4489851394767922801101181975315060248607784897872987711670915562081592980123434177080955359170429220984215973671146011884876388587501 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4489851394767922801101181975315060248607784897872987711670915562081592980123434177080955359170429220984215973671146011884876388587501 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanP6) / (13 : Rat)) = N3.frac (4489851394767922801101181975315060248607784897872987711670915562081592980123434177080955359170429220984215973671146011884876388587501) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((15525813467681546964660996637909118697487203193094037429700830402971646924898145234821700468155661733901113527462587884186384025233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4489851394767922801101181975315060248607784897872987711670915562081592980123434177080955359170429220984215973671146011884876388587501 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (61001059507702476867870836032173223874988552306852263404608019882412402340865126440194595794929173697970739009745231715014662307255145001443685677464863891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanH0) - ((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanP6) / (13 : Rat))) = N3.frac (61001059507702476867870836032173223874988552306852263404608019882412402340865126440194595794929173697970739009745231715014662307255145001443685677464863891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((15525813467681546964660996637909118697487203193094037429700830402971646924898145234821700468155661733901113527462587884186384025233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4489851394767922801101181975315060248607784897872987711670915562081592980123434177080955359170429220984215973671146011884876388587501 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (61001059507702476871328021606144524431836462427844859796036014253774602878851731422997422389624218014323074636306462215172508606981927430595040496677239661 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanH0) + ((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanP6) / (13 : Rat))) = N3.frac (61001059507702476871328021606144524431836462427844859796036014253774602878851731422997422389624218014323074636306462215172508606981927430595040496677239661) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((31992475003 : Int) * 549755813888 - (15996237501 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082F02AtanUp - q11EdgeS005G025082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((61001059507702476871328021606144524431836462427844859796036014253774602878851731422997422389624218014323074636306462215172508606981927430595040496677239661 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (61001059509609746340850914809033305454189342964987405414204737472774856856259566573484840227600552492574146085971371125116678546873494461634449416105704301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanH0) + ((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F02AtanUp - q11EdgeS005G025082F02AtanDown)) = N3.frac (61001059509609746340850914809033305454189342964987405414204737472774856856259566573484840227600552492574146085971371125116678546873494461634449416105704301) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G025082F02AtanSeries.lo = N3.frac (61001059507702476867870836032173223874988552306852263404608019882412402340865126440194595794929173697970739009745231715014662307255145001443685677464863891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd737dc031aed88e
  have hBridge52 : q11EdgeS005G025082F02AtanSeries.hi = N3.frac (61001059509609746340850914809033305454189342964987405414204737472774856856259566573484840227600552492574146085971371125116678546873494461634449416105704301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96c4eac107b342fa
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (61001059507702476867870836032173223874988552306852263404608019882412402340865126440194595794929173697970739009745231715014662307255145001443685677464863891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (61001059507702476867870836032173223874988552306852263404608019882412402340865126440194595794929173697970739009745231715014662307255145001443685677464863891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanH0) - ((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanP6) / (13 : Rat))) = q11EdgeS005G025082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (61001059509609746340850914809033305454189342964987405414204737472774856856259566573484840227600552492574146085971371125116678546873494461634449416105704301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (61001059509609746340850914809033305454189342964987405414204737472774856856259566573484840227600552492574146085971371125116678546873494461634449416105704301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanH0) + ((q11EdgeS005G025082F02AtanDown * q11EdgeS005G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G025082F02AtanUp - q11EdgeS005G025082F02AtanDown)) = q11EdgeS005G025082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ebec859262609393 : q11EdgeS005G025082F02AtanShifted.lo = N3.frac (54811213461317722109035131366141629867531514334292012281351406453887580360310689430659156626463508926851616466985466037390371335038916936100992672563979961515259077493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24cc9ba875a1a923 : q11EdgeS005G025082F02AtanShifted.hi = N3.frac (54811213461499613500519793297651148513238767824061605353417604489234232636241436624701787655909992558775696684358500885467792936358927085863475661408656212584458522820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanShifted_exact : atanS q11EdgeS005G025082F02AtanReduced = q11EdgeS005G025082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082F02AtanReduced q11EdgeS005G025082F02AtanRatio q11EdgeS005G025082F02AtanIndex q11EdgeS005G025082F02AtanSeries q11EdgeS005G025082F02AtanShifted
    q11EdgeS005G025082F02AtanIndex_exact q11EdgeS005G025082F02AtanRatio_exact q11EdgeS005G025082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082F02AtanSeries.lo = N3.frac (61001059507702476867870836032173223874988552306852263404608019882412402340865126440194595794929173697970739009745231715014662307255145001443685677464863891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd737dc031aed88e
  have hBridge9 : q11EdgeS005G025082F02AtanSeries.hi = N3.frac (61001059509609746340850914809033305454189342964987405414204737472774856856259566573484840227600552492574146085971371125116678546873494461634449416105704301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96c4eac107b342fa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (61001059507702476867870836032173223874988552306852263404608019882412402340865126440194595794929173697970739009745231715014662307255145001443685677464863891 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (54811213461317722109035131366141629867531514334292012281351406453887580360310689430659156626463508926851616466985466037390371335038916936100992672563979961515259077493283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G025082F02AtanSeries.lo) = N3.frac (54811213461317722109035131366141629867531514334292012281351406453887580360310689430659156626463508926851616466985466037390371335038916936100992672563979961515259077493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (61001059509609746340850914809033305454189342964987405414204737472774856856259566573484840227600552492574146085971371125116678546873494461634449416105704301 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (54811213461499613500519793297651148513238767824061605353417604489234232636241436624701787655909992558775696684358500885467792936358927085863475661408656212584458522820061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G025082F02AtanSeries.hi) = N3.frac (54811213461499613500519793297651148513238767824061605353417604489234232636241436624701787655909992558775696684358500885467792936358927085863475661408656212584458522820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082F02AtanShifted.lo = N3.frac (54811213461317722109035131366141629867531514334292012281351406453887580360310689430659156626463508926851616466985466037390371335038916936100992672563979961515259077493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ebec859262609393
  have hBridge21 : q11EdgeS005G025082F02AtanShifted.hi = N3.frac (54811213461499613500519793297651148513238767824061605353417604489234232636241436624701787655909992558775696684358500885467792936358927085863475661408656212584458522820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24cc9ba875a1a923
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (54811213461317722109035131366141629867531514334292012281351406453887580360310689430659156626463508926851616466985466037390371335038916936100992672563979961515259077493283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (54811213461317722109035131366141629867531514334292012281351406453887580360310689430659156626463508926851616466985466037390371335038916936100992672563979961515259077493283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G025082F02AtanSeries.lo) = q11EdgeS005G025082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (54811213461499613500519793297651148513238767824061605353417604489234232636241436624701787655909992558775696684358500885467792936358927085863475661408656212584458522820061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (54811213461499613500519793297651148513238767824061605353417604489234232636241436624701787655909992558775696684358500885467792936358927085863475661408656212584458522820061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G025082F02AtanSeries.hi) = q11EdgeS005G025082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_03407fb74743eb52 : q11EdgeS005G025082F02AtanPositive.lo = N3.frac (259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40b97a8db9cf6db1 : q11EdgeS005G025082F02AtanPositive.hi = N3.frac (259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082F02AtanPositive_exact : atanP q11EdgeS005G025082F02AtanMagnitude = q11EdgeS005G025082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082F02AtanMagnitude q11EdgeS005G025082F02AtanReduced q11EdgeS005G025082F02AtanShifted q11EdgeS005G025082F02AtanPositive
    q11EdgeS005G025082F02AtanReduced_exact q11EdgeS005G025082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F02AtanMagnitude = N3.frac (109565768472394204845581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 30803548413650000000000 < (109565768472394204845581 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G025082F02AtanShifted.lo = N3.frac (54811213461317722109035131366141629867531514334292012281351406453887580360310689430659156626463508926851616466985466037390371335038916936100992672563979961515259077493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ebec859262609393
  have hBridge24 : q11EdgeS005G025082F02AtanShifted.hi = N3.frac (54811213461499613500519793297651148513238767824061605353417604489234232636241436624701787655909992558775696684358500885467792936358927085863475661408656212584458522820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24cc9ba875a1a923
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (54811213461499613500519793297651148513238767824061605353417604489234232636241436624701787655909992558775696684358500885467792936358927085863475661408656212584458522820061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082F02AtanShifted.hi) = N3.frac (259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (54811213461317722109035131366141629867531514334292012281351406453887580360310689430659156626463508926851616466985466037390371335038916936100992672563979961515259077493283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082F02AtanShifted.lo) = N3.frac (259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G025082F02AtanPositive.lo = N3.frac (259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03407fb74743eb52
  have hBridge46 : q11EdgeS005G025082F02AtanPositive.hi = N3.frac (259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40b97a8db9cf6db1
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082F02AtanShifted.hi) = q11EdgeS005G025082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082F02AtanShifted.lo) = q11EdgeS005G025082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G025082F02AtanValue_exact : atanI q11EdgeS005G025082F02AtanArgument = q11EdgeS005G025082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082F02AtanArgument q11EdgeS005G025082F02AtanMagnitude q11EdgeS005G025082F02AtanPositive q11EdgeS005G025082F02AtanValue
    q11EdgeS005G025082F02AtanMagnitude_exact q11EdgeS005G025082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F02AtanArgument = N3.frac (109565768472394204845581) (30803548413650000000000) := by simp only [q11EdgeS005G025082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 30803548413650000000000 ≤ (109565768472394204845581 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G025082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082F02AtanPositive.lo = N3.frac (259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03407fb74743eb52
  have hBridge10 : q11EdgeS005G025082F02AtanPositive.hi = N3.frac (259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40b97a8db9cf6db1
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1425768486572 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 177301361516562742094459921895310583833673365595330385055251761824200317032767478452161239340646152843696004178750355337730580699087002449698101798973572440225656428560384 rfl
  have hInt13 : (259335012917359123071379195253040562328360527069763353385294720905088374164223809314542542146877108020199412175204393732726505233396553808872632356964484848389458031706659 : Int) * 1099511627776 < ((1425768486572 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22690337610880984216770723034158822377804825816358326753389269637239498042981986235226050846013396796687148336611438551443398414830922260164072036290427559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS005G025082F02AtanPositive.lo) = N3.frac (1425768486572) 1099511627776 := root129_rdn_cert (1425768486572 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1425768486574 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 177301363418327314680838799897147728909892953718152308389133353072248722349932383142212348878121633907076873607331027621405045854583746177990180081556171359772639003410431 rfl
  have hInt17 : (259335012917541014463863815680187299605623933784180293488418309897493469999197761665892372251702338975560428843510726329005842597293372928080985241378750723007968346209757 : Int) * 1099511627776 ≤ (1425768486574 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22690335709116411630391845032321677301585237693536403419507678389191092725817081545174941308537915733306278908030766267768933259334178531871993753707828640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS005G025082F02AtanPositive.hi) = N3.frac (1425768486574) 1099511627776 := root129_rup_cert (1425768486574 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G025082F02AtanValue.lo = N3.frac (356442121643) (274877906944) := by simp only [q11EdgeS005G025082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G025082F02AtanValue.hi = N3.frac (712884243287) (549755813888) := by simp only [q11EdgeS005G025082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1425768486572 : Int) * 274877906944 = (356442121643 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G025082F02AtanPositive.lo) = q11EdgeS005G025082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1425768486574 : Int) * 549755813888 = (712884243287 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G025082F02AtanPositive.hi) = q11EdgeS005G025082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G025082F02 : EV := ⟨⟨((278585436975 : Rat) / 274877906944), ((1114341747905 : Rat) / 1099511627776)⟩, ⟨((558784193985 : Rat) / 549755813888), ((1117568387971 : Rat) / 1099511627776)⟩, ⟨((356442121643 : Rat) / 274877906944), ((712884243287 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G025082F02AtU_exact : edge q11EdgeS005G025082F02U q11EdgeS005G025082Y = q11EdgeS005G025082F02 := by
  refine q11Edge082_exact q11EdgeS005G025082F02U q11EdgeS005G025082Y q11EdgeS005G025082F02LogArgument q11EdgeS005G025082F02AtanArgument q11EdgeS005G025082F02LogValue q11EdgeS005G025082F02AtanValue q11EdgeS005G025082F02
    q11EdgeS005G025082F02LogArgument_exact q11EdgeS005G025082F02AtanArgument_exact q11EdgeS005G025082F02LogValue_exact q11EdgeS005G025082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082F02U = N3.frac (109565768472394204845581) (41187662129710700845000) := by simp only [q11EdgeS005G025082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 41187662129710700845000 ≤ (109565768472394204845581 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G025082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082F02LogValue.lo = N3.frac (558784193985) (274877906944) := by simp only [q11EdgeS005G025082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082F02LogValue.hi = N3.frac (1117568387971) (549755813888) := by simp only [q11EdgeS005G025082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (558784193985 : Int) * (549755813888 : Int) = (558784193985 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.lo) = N3.frac (558784193985) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1117568387971 : Int) * (1099511627776 : Int) = (1117568387971 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.hi) = N3.frac (1117568387971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082F02AtanValue.lo = N3.frac (356442121643) (274877906944) := by simp only [q11EdgeS005G025082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082F02AtanValue.hi = N3.frac (712884243287) (549755813888) := by simp only [q11EdgeS005G025082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((558784193985 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (9028380097 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.lo) - (1 : Rat)) = N3.frac (9028380097) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (22643156716263061769025864335360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (109565768472394204845581 : Int) * (9028380097 : Int) * (22643156716263061769025864335360000 : Int) = (989201403388673932965984458801357 : Int) * 41187662129710700845000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.lo) - (1 : Rat))) = N3.frac (989201403388673932965984458801357) (22643156716263061769025864335360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (356442121643 : Int) * (17689966184580517007051456512 : Int) = (17155753360459801533792109375 : Int) * 8237532425942140169 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082F02AtanValue.lo) = N3.frac (17155753360459801533792109375) (17689966184580517007051456512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22643156716263061769025864335360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (22643156716263061769025864335360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((989201403388673932965984458801357 : Int) * 17689966184580517007051456512 + (17155753360459801533792109375 : Int) * 22643156716263061769025864335360000) * (22643156716263061769025864335360000 : Int) = (22948565704777219896219884458801357 : Int) * 22643156716263061769025864335360000 * 17689966184580517007051456512 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F02AtanValue.lo)) = N3.frac (22948565704777219896219884458801357) (22643156716263061769025864335360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1117568387971 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (18056760195 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.hi) - (1 : Rat)) = N3.frac (18056760195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9057262686505224707610345734144000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (109565768472394204845581 : Int) * (18056760195 : Int) * (9057262686505224707610345734144000 : Int) = (395680561377382726880872624489659 : Int) * 41187662129710700845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.hi) - (1 : Rat))) = N3.frac (395680561377382726880872624489659) (9057262686505224707610345734144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (712884243287 : Int) * (35379932369161034014102913024 : Int) = (34311506720967733611980546875 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082F02AtanValue.hi) = N3.frac (34311506720967733611980546875) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9057262686505224707610345734144000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (9057262686505224707610345734144000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((395680561377382726880872624489659 : Int) * 35379932369161034014102913024 + (34311506720967733611980546875 : Int) * 9057262686505224707610345734144000) * (9057262686505224707610345734144000 : Int) = (9179426281945122531547892624489659 : Int) * 9057262686505224707610345734144000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F02AtanValue.hi)) = N3.frac (9179426281945122531547892624489659) (9057262686505224707610345734144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22643156716263061769025864335360000 : Nat) := by decide +kernel
  have hInt79 : (1114341747900 : Int) * 22643156716263061769025864335360000 ≤ (22948565704777219896219884458801357 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (22948565704777219896219884458801357 : Int) * 1099511627776 < ((1114341747900 : Int)+1) * 22643156716263061769025864335360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F02AtanValue.lo))) = N3.frac (1114341747900) 1099511627776 := root129_rdn_cert (1114341747900 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9057262686505224707610345734144000 : Nat) := by decide +kernel
  have hInt83 : ((1114341747905 : Int)-1) * 9057262686505224707610345734144000 < (9179426281945122531547892624489659 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (9179426281945122531547892624489659 : Int) * 1099511627776 ≤ (1114341747905 : Int) * 9057262686505224707610345734144000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F02AtanValue.hi))) = N3.frac (1114341747905) 1099511627776 := root129_rup_cert (1114341747905 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082F02.g.lo = N3.frac (278585436975) (274877906944) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1114341747900 : Int) * 274877906944 = (278585436975 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F02AtanValue.lo))) = q11EdgeS005G025082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082F02.g.hi = N3.frac (1114341747905) (1099511627776) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1114341747905 : Int) * 1099511627776 = (1114341747905 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082F02AtanValue.hi))) = q11EdgeS005G025082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082F02.l.lo = N3.frac (558784193985) (549755813888) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (558784193985 : Int) * 549755813888 = (558784193985 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.lo) = q11EdgeS005G025082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082F02.l.hi = N3.frac (1117568387971) (1099511627776) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1117568387971 : Int) * 1099511627776 = (1117568387971 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082F02LogValue.hi) = q11EdgeS005G025082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082F02.a.lo = N3.frac (356442121643) (274877906944) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (356442121643 : Int) * 274877906944 = (356442121643 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082F02AtanValue.lo = q11EdgeS005G025082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082F02.a.hi = N3.frac (712884243287) (549755813888) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (712884243287 : Int) * 549755813888 = (712884243287 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082F02AtanValue.hi = q11EdgeS005G025082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082F02_exact : edge (q11EdgeS005G025082X + frequencyEdge 2) q11EdgeS005G025082Y = q11EdgeS005G025082F02 := by
  rw [q11EdgeS005G025082F02U_exact]
  exact q11EdgeS005G025082F02AtU_exact

end Li2Lean.P0.Q11Data
end
