/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G029.Coordinates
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

def q11EdgeS005G029082F03U : Rat := ((6765811655671110261 : Rat) / 1924364635402445000)
def q11EdgeS005G029082F03LogArgument : Rat := ((46955713370579295504840672892419488121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082F03AtanArgument : Rat := ((2255270551890370087 : Rat) / 362016882750000000)
theorem q11EdgeS005G029082F03U_exact : q11EdgeS005G029082X + frequencyEdge 3 = q11EdgeS005G029082F03U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 2 + (7 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (6765811655671110261 : Int) * 1924364635402445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X + frequencyEdge 3) = N3.frac (6765811655671110261) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082F03U = N3.frac (6765811655671110261) (1924364635402445000) := by simp only [q11EdgeS005G029082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6765811655671110261 : Int) * 1924364635402445000 = (6765811655671110261 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X + frequencyEdge 3) = q11EdgeS005G029082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082F03LogArgument_exact : q11EdgeS005G029082F03U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082F03LogArgument := by
  have hBridge1 : q11EdgeS005G029082F03U = N3.frac (6765811655671110261) (1924364635402445000) := by simp only [q11EdgeS005G029082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6765811655671110261 : Int) * (6765811655671110261 : Int) * (3703179249987585076227111978025000000 : Int) = (45776207360015050276778172892419488121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F03U * q11EdgeS005G029082F03U) = N3.frac (45776207360015050276778172892419488121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03U ^ 2) = (q11EdgeS005G029082F03U * q11EdgeS005G029082F03U) := pow_two q11EdgeS005G029082F03U
  have hBridge8 : (q11EdgeS005G029082F03U ^ 2) = N3.frac (45776207360015050276778172892419488121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217210129650000 : Int) * (217210129650000 : Int) * (148127169999503403049084479121 : Int) = (47180240422569809122500000000 : Int) * 384872927080489 * 384872927080489 := by decide +kernel
  have hBridge14 : (q11EdgeS005G029082Y * q11EdgeS005G029082Y) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G029082Y ^ 2) = (q11EdgeS005G029082Y * q11EdgeS005G029082Y) := pow_two q11EdgeS005G029082Y
  have hBridge16 : (q11EdgeS005G029082Y ^ 2) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := hBridge15.trans hBridge14
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((45776207360015050276778172892419488121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (46955713370579295504840672892419488121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082F03U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (46955713370579295504840672892419488121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082F03LogArgument = N3.frac (46955713370579295504840672892419488121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46955713370579295504840672892419488121 : Int) * 3703179249987585076227111978025000000 = (46955713370579295504840672892419488121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082F03U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082F03AtanArgument_exact : q11EdgeS005G029082F03U / q11EdgeS005G029082Y = q11EdgeS005G029082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G029082F03U = N3.frac (6765811655671110261) (1924364635402445000) := by simp only [q11EdgeS005G029082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6765811655671110261 : Int) * 384872927080489 * (362016882750000000 : Int) = (2255270551890370087 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F03U / q11EdgeS005G029082Y) = N3.frac (2255270551890370087) (362016882750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082F03AtanArgument = N3.frac (2255270551890370087) (362016882750000000) := by simp only [q11EdgeS005G029082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2255270551890370087 : Int) * 362016882750000000 = (2255270551890370087 : Int) * 362016882750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F03U / q11EdgeS005G029082Y) = q11EdgeS005G029082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082F03LogK : Int := 4
def q11EdgeS005G029082F03LogDown : Rat := ((871351839801 : Rat) / 1099511627776)
def q11EdgeS005G029082F03LogUp : Rat := ((435675919901 : Rat) / 549755813888)
def q11EdgeS005G029082F03LogY : Rat := ((-228159787975 : Rat) / 1970863467577)
theorem q11EdgeS005G029082F03LogK_exact : logRed q11EdgeS005G029082F03LogArgument = q11EdgeS005G029082F03LogK := by
  have hBridge1 : q11EdgeS005G029082F03LogArgument = N3.frac (46955713370579295504840672892419488121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1709658368479717189126853807512478281 : Int) * 46955713370579295504840672892419488121 + (-21678191330385903812751432396214437686 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082F03LogArgument.num = (46955713370579295504840672892419488121 : Int) ∧ q11EdgeS005G029082F03LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (1709658368479717189126853807512478281) (-21678191330385903812751432396214437686) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 46955713370579295504840672892419488121 := by decide +kernel
  have hInt6 : (46955713370579295504840672892419488121 : Nat) < 2 ^ (125 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 46955713370579295504840672892419488121 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (59250867999801361219633791648400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46955713370579295504840672892419488121 : Int) * 1 * (59250867999801361219633791648400000000 : Int) = (46955713370579295504840672892419488121 : Int) * 3703179249987585076227111978025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F03LogArgument / pow2z (4 : Int)) = N3.frac (46955713370579295504840672892419488121) (59250867999801361219633791648400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (59250867999801361219633791648400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (46955713370579295504840672892419488121 : Int) * 3 ≤ (4 : Int) * 59250867999801361219633791648400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (59250867999801361219633791648400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 59250867999801361219633791648400000000 ≤ (46955713370579295504840672892419488121 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 121 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 46955713370579295504840672892419488121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G029082F03LogDown_exact : rdn (q11EdgeS005G029082F03LogArgument / pow2z q11EdgeS005G029082F03LogK) = q11EdgeS005G029082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G029082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F03LogArgument = N3.frac (46955713370579295504840672892419488121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59250867999801361219633791648400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46955713370579295504840672892419488121 : Int) * 1 * (59250867999801361219633791648400000000 : Int) = (46955713370579295504840672892419488121 : Int) * 3703179249987585076227111978025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F03LogArgument / pow2z q11EdgeS005G029082F03LogK) = N3.frac (46955713370579295504840672892419488121) (59250867999801361219633791648400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (59250867999801361219633791648400000000 : Nat) := by decide +kernel
  have hInt17 : (871351839801 : Int) * 59250867999801361219633791648400000000 ≤ (46955713370579295504840672892419488121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (46955713370579295504840672892419488121 : Int) * 1099511627776 < ((871351839801 : Int)+1) * 59250867999801361219633791648400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082F03LogArgument / pow2z q11EdgeS005G029082F03LogK)) = N3.frac (871351839801) 1099511627776 := root129_rdn_cert (871351839801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082F03LogDown = N3.frac (871351839801) (1099511627776) := by simp only [q11EdgeS005G029082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (871351839801 : Int) * 1099511627776 = (871351839801 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082F03LogArgument / pow2z q11EdgeS005G029082F03LogK)) = q11EdgeS005G029082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082F03LogUp_exact : rup (q11EdgeS005G029082F03LogArgument / pow2z q11EdgeS005G029082F03LogK) = q11EdgeS005G029082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G029082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F03LogArgument = N3.frac (46955713370579295504840672892419488121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59250867999801361219633791648400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46955713370579295504840672892419488121 : Int) * 1 * (59250867999801361219633791648400000000 : Int) = (46955713370579295504840672892419488121 : Int) * 3703179249987585076227111978025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F03LogArgument / pow2z q11EdgeS005G029082F03LogK) = N3.frac (46955713370579295504840672892419488121) (59250867999801361219633791648400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (59250867999801361219633791648400000000 : Nat) := by decide +kernel
  have hInt17 : ((871351839802 : Int)-1) * 59250867999801361219633791648400000000 < (46955713370579295504840672892419488121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (46955713370579295504840672892419488121 : Int) * 1099511627776 ≤ (871351839802 : Int) * 59250867999801361219633791648400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082F03LogArgument / pow2z q11EdgeS005G029082F03LogK)) = N3.frac (871351839802) 1099511627776 := root129_rup_cert (871351839802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082F03LogUp = N3.frac (435675919901) (549755813888) := by simp only [q11EdgeS005G029082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (871351839802 : Int) * 549755813888 = (435675919901 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082F03LogArgument / pow2z q11EdgeS005G029082F03LogK)) = q11EdgeS005G029082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082F03LogY_exact : logCoordinate q11EdgeS005G029082F03LogDown = q11EdgeS005G029082F03LogY := by
  have hBridge1 : q11EdgeS005G029082F03LogDown = N3.frac (871351839801) (1099511627776) := by simp only [q11EdgeS005G029082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((871351839801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-228159787975 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082F03LogDown - (1 : Rat)) = N3.frac (-228159787975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((871351839801 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1970863467577 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F03LogDown + (1 : Rat)) = N3.frac (1970863467577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-228159787975 : Int) * 1099511627776 * (1970863467577 : Int) = (-228159787975 : Int) * 1099511627776 * (1970863467577 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082F03LogDown - (1 : Rat)) / (q11EdgeS005G029082F03LogDown + (1 : Rat))) = N3.frac (-228159787975) (1970863467577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082F03LogDown = ((q11EdgeS005G029082F03LogDown - (1 : Rat)) / (q11EdgeS005G029082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082F03LogDown = N3.frac (-228159787975) (1970863467577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-228159787975 : Int) * 1970863467577 = (-228159787975 : Int) * 1970863467577 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082F03LogDown = q11EdgeS005G029082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082F03LogH0 : Rat := ((87933035848239050120407083685458033051032361393432721366878831246590557236447669981935601813907162908117369013547428138859876 : Rat) / 87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251)
def q11EdgeS005G029082F03LogH1 : Rat := ((7573175364514222120435070009238010896096959201585669854151584597914018054487307061890824682331945473 : Rat) / 22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419)
def q11EdgeS005G029082F03LogH2 : Rat := ((5858082008253647985588815303945419200013902693061182420970794447076864171936 : Rat) / 29009779996725514400697697943308499701655051837544162777797959767892394969055)
def q11EdgeS005G029082F03LogH3 : Rat := ((1509433510331247247966346051261926422209711333308559 : Rat) / 10455851153918846391529375228896449194406843816587413)
def q11EdgeS005G029082F03LogH4 : Rat := ((43195842885765174424165844 : Rat) / 384545977975134016494841971)
def q11EdgeS005G029082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F03LogP1 : Rat := ((52056888848796954600625 : Rat) / 3884302807829636530250929)
def q11EdgeS005G029082F03LogP2 : Rat := ((2709919676616000721227910849295457353250390625 : Rat) / 15087808302913198256175144630442206629735705363041)
def q11EdgeS005G029082F03LogP3 : Rat := ((141069987394766937276852523163297804199983222055792634606172119140625 : Rat) / 58605616155001039193328682713754544851828387550594268237975676298772515089)
def q11EdgeS005G029082F03LogP4 : Rat := ((7343664653710569926150869870312567574015623717227436310595755171440507361619726715087890625 : Rat) / 227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681)
def q11EdgeS005G029082F03LogP5 : Rat := ((382288334621050116739589237497210207459011634697969181283755701057503139287039502801793508573750763034820556640625 : Rat) / 884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649)
def q11EdgeS005G029082F03LogP6 : Rat := ((19900741343559702575191736454073654447680926618848131734805980899305310727812826668868335565065680395917951923379208335936069488525390625 : Rat) / 3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921)
theorem q11EdgeS005G029082F03LogH6_exact : hsum (q11EdgeS005G029082F03LogY ^ 2) 6 0 = q11EdgeS005G029082F03LogH6 := by
  have hBridge1 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge8 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082F03LogH5_exact : hsum (q11EdgeS005G029082F03LogY ^ 2) 5 1 = q11EdgeS005G029082F03LogH5 := by
  have hBridge1 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge8 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52056888848796954600625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3884302807829636530250929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH6)) = q11EdgeS005G029082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 5 0 q11EdgeS005G029082F03LogH6 q11EdgeS005G029082F03LogH5 q11EdgeS005G029082F03LogH6_exact hBridge32
theorem q11EdgeS005G029082F03LogH4_exact : hsum (q11EdgeS005G029082F03LogY ^ 2) 4 2 = q11EdgeS005G029082F03LogH4 := by
  have hBridge1 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge8 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F03LogH4 = N3.frac (43195842885765174424165844) (384545977975134016494841971) := by simp only [q11EdgeS005G029082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42727330886126001832760219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52056888848796954600625 : Int) * (1 : Int) * (42727330886126001832760219 : Int) = (52056888848796954600625 : Int) * 3884302807829636530250929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH5) = N3.frac (52056888848796954600625) (42727330886126001832760219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42727330886126001832760219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (384545977975134016494841971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42727330886126001832760219 + (52056888848796954600625 : Int) * 9) * (384545977975134016494841971 : Int) = (43195842885765174424165844 : Int) * 9 * 42727330886126001832760219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH5)) = N3.frac (43195842885765174424165844) (384545977975134016494841971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384545977975134016494841971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384545977975134016494841971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43195842885765174424165844 : Int) * 384545977975134016494841971 = (43195842885765174424165844 : Int) * 384545977975134016494841971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH5)) = q11EdgeS005G029082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 4 1 q11EdgeS005G029082F03LogH5 q11EdgeS005G029082F03LogH4 q11EdgeS005G029082F03LogH5_exact hBridge32
theorem q11EdgeS005G029082F03LogH3_exact : hsum (q11EdgeS005G029082F03LogY ^ 2) 3 3 = q11EdgeS005G029082F03LogH3 := by
  have hBridge1 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge8 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F03LogH3 = N3.frac (1509433510331247247966346051261926422209711333308559) (10455851153918846391529375228896449194406843816587413) := by simp only [q11EdgeS005G029082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F03LogH4 = N3.frac (43195842885765174424165844) (384545977975134016494841971) := by simp only [q11EdgeS005G029082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (384545977975134016494841971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1493693021988406627361339318413778456343834830941059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52056888848796954600625 : Int) * (43195842885765174424165844 : Int) * (1493693021988406627361339318413778456343834830941059 : Int) = (2248641191834374372143818978306852266553786052500 : Int) * 3884302807829636530250929 * 384545977975134016494841971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH4) = N3.frac (2248641191834374372143818978306852266553786052500) (1493693021988406627361339318413778456343834830941059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1493693021988406627361339318413778456343834830941059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10455851153918846391529375228896449194406843816587413 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1493693021988406627361339318413778456343834830941059 + (2248641191834374372143818978306852266553786052500 : Int) * 7) * (10455851153918846391529375228896449194406843816587413 : Int) = (1509433510331247247966346051261926422209711333308559 : Int) * 7 * 1493693021988406627361339318413778456343834830941059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH4)) = N3.frac (1509433510331247247966346051261926422209711333308559) (10455851153918846391529375228896449194406843816587413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10455851153918846391529375228896449194406843816587413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10455851153918846391529375228896449194406843816587413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1509433510331247247966346051261926422209711333308559 : Int) * 10455851153918846391529375228896449194406843816587413 = (1509433510331247247966346051261926422209711333308559 : Int) * 10455851153918846391529375228896449194406843816587413 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH4)) = q11EdgeS005G029082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 3 2 q11EdgeS005G029082F03LogH4 q11EdgeS005G029082F03LogH3 q11EdgeS005G029082F03LogH4_exact hBridge32
theorem q11EdgeS005G029082F03LogH2_exact : hsum (q11EdgeS005G029082F03LogY ^ 2) 2 4 = q11EdgeS005G029082F03LogH2 := by
  have hBridge1 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge8 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F03LogH2 = N3.frac (5858082008253647985588815303945419200013902693061182420970794447076864171936) (29009779996725514400697697943308499701655051837544162777797959767892394969055) := by simp only [q11EdgeS005G029082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F03LogH3 = N3.frac (1509433510331247247966346051261926422209711333308559) (10455851153918846391529375228896449194406843816587413) := by simp only [q11EdgeS005G029082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10455851153918846391529375228896449194406843816587413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5801955999345102880139539588661699940331010367508832555559591953578478993811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52056888848796954600625 : Int) * (1509433510331247247966346051261926422209711333308559 : Int) * (5801955999345102880139539588661699940331010367508832555559591953578478993811 : Int) = (11225201781709021089855143056743851936578465110469973082240498699677035625 : Int) * 3884302807829636530250929 * 10455851153918846391529375228896449194406843816587413 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH3) = N3.frac (11225201781709021089855143056743851936578465110469973082240498699677035625) (5801955999345102880139539588661699940331010367508832555559591953578478993811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5801955999345102880139539588661699940331010367508832555559591953578478993811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29009779996725514400697697943308499701655051837544162777797959767892394969055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5801955999345102880139539588661699940331010367508832555559591953578478993811 + (11225201781709021089855143056743851936578465110469973082240498699677035625 : Int) * 5) * (29009779996725514400697697943308499701655051837544162777797959767892394969055 : Int) = (5858082008253647985588815303945419200013902693061182420970794447076864171936 : Int) * 5 * 5801955999345102880139539588661699940331010367508832555559591953578478993811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH3)) = N3.frac (5858082008253647985588815303945419200013902693061182420970794447076864171936) (29009779996725514400697697943308499701655051837544162777797959767892394969055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29009779996725514400697697943308499701655051837544162777797959767892394969055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29009779996725514400697697943308499701655051837544162777797959767892394969055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5858082008253647985588815303945419200013902693061182420970794447076864171936 : Int) * 29009779996725514400697697943308499701655051837544162777797959767892394969055 = (5858082008253647985588815303945419200013902693061182420970794447076864171936 : Int) * 29009779996725514400697697943308499701655051837544162777797959767892394969055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH3)) = q11EdgeS005G029082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 2 3 q11EdgeS005G029082F03LogH3 q11EdgeS005G029082F03LogH2 q11EdgeS005G029082F03LogH3_exact hBridge32
theorem q11EdgeS005G029082F03LogH1_exact : hsum (q11EdgeS005G029082F03LogY ^ 2) 1 5 = q11EdgeS005G029082F03LogH1 := by
  have hBridge1 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge8 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F03LogH1 = N3.frac (7573175364514222120435070009238010896096959201585669854151584597914018054487307061890824682331945473) (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419) := by simp only [q11EdgeS005G029082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F03LogH2 = N3.frac (5858082008253647985588815303945419200013902693061182420970794447076864171936) (29009779996725514400697697943308499701655051837544162777797959767892394969055) := by simp only [q11EdgeS005G029082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29009779996725514400697697943308499701655051837544162777797959767892394969055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52056888848796954600625 : Int) * (5858082008253647985588815303945419200013902693061182420970794447076864171936 : Int) * (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 : Int) = (60990704794159479436726469618708458641982304418543824193424875476146197364845004590910125242612000 : Int) * 3884302807829636530250929 * 29009779996725514400697697943308499701655051837544162777797959767892394969055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH2) = N3.frac (60990704794159479436726469618708458641982304418543824193424875476146197364845004590910125242612000) (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 + (60990704794159479436726469618708458641982304418543824193424875476146197364845004590910125242612000 : Int) * 3) * (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 : Int) = (7573175364514222120435070009238010896096959201585669854151584597914018054487307061890824682331945473 : Int) * 3 * 22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH2)) = N3.frac (7573175364514222120435070009238010896096959201585669854151584597914018054487307061890824682331945473) (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7573175364514222120435070009238010896096959201585669854151584597914018054487307061890824682331945473 : Int) * 22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 = (7573175364514222120435070009238010896096959201585669854151584597914018054487307061890824682331945473 : Int) * 22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH2)) = q11EdgeS005G029082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 1 4 q11EdgeS005G029082F03LogH2 q11EdgeS005G029082F03LogH1 q11EdgeS005G029082F03LogH2_exact hBridge32
theorem q11EdgeS005G029082F03LogH0_exact : hsum (q11EdgeS005G029082F03LogY ^ 2) 0 6 = q11EdgeS005G029082F03LogH0 := by
  have hBridge1 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge8 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F03LogH0 = N3.frac (87933035848239050120407083685458033051032361393432721366878831246590557236447669981935601813907162908117369013547428138859876) (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251) := by simp only [q11EdgeS005G029082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F03LogH1 = N3.frac (7573175364514222120435070009238010896096959201585669854151584597914018054487307061890824682331945473) (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419) := by simp only [q11EdgeS005G029082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (52056888848796954600625 : Int) * (7573175364514222120435070009238010896096959201585669854151584597914018054487307061890824682331945473 : Int) * (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 : Int) = (394235948182964221386760829559125338265188476222004391438970037142017288624952418814399088487849939269617533202113991720625 : Int) * 3884302807829636530250929 * 22536553979160187922995030618857907312364930691501378089874479167313615571367386171899743671268000419 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH1) = N3.frac (394235948182964221386760829559125338265188476222004391438970037142017288624952418814399088487849939269617533202113991720625) (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 + (394235948182964221386760829559125338265188476222004391438970037142017288624952418814399088487849939269617533202113991720625 : Int) * 1) * (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 : Int) = (87933035848239050120407083685458033051032361393432721366878831246590557236447669981935601813907162908117369013547428138859876 : Int) * 1 * 87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH1)) = N3.frac (87933035848239050120407083685458033051032361393432721366878831246590557236447669981935601813907162908117369013547428138859876) (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (87933035848239050120407083685458033051032361393432721366878831246590557236447669981935601813907162908117369013547428138859876 : Int) * 87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 = (87933035848239050120407083685458033051032361393432721366878831246590557236447669981935601813907162908117369013547428138859876 : Int) * 87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F03LogY ^ 2) * q11EdgeS005G029082F03LogH1)) = q11EdgeS005G029082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 0 5 q11EdgeS005G029082F03LogH1 q11EdgeS005G029082F03LogH0 q11EdgeS005G029082F03LogH1_exact hBridge32
theorem q11EdgeS005G029082F03LogP0_exact : (q11EdgeS005G029082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F03LogP0 := by
  have hBridge1 : q11EdgeS005G029082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082F03LogP1_exact : (q11EdgeS005G029082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F03LogP1 := by
  have hBridge1 : q11EdgeS005G029082F03LogP1 = N3.frac (52056888848796954600625) (3884302807829636530250929) := by simp only [q11EdgeS005G029082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge10 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (52056888848796954600625 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1 * 3884302807829636530250929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F03LogP0 * (q11EdgeS005G029082F03LogY ^ 2)) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52056888848796954600625 : Int) * 3884302807829636530250929 = (52056888848796954600625 : Int) * 3884302807829636530250929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F03LogP0 * (q11EdgeS005G029082F03LogY ^ 2)) = q11EdgeS005G029082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 0 q11EdgeS005G029082F03LogP0 q11EdgeS005G029082F03LogP1 q11EdgeS005G029082F03LogP0_exact hBridge19
theorem q11EdgeS005G029082F03LogP2_exact : (q11EdgeS005G029082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F03LogP2 := by
  have hBridge1 : q11EdgeS005G029082F03LogP2 = N3.frac (2709919676616000721227910849295457353250390625) (15087808302913198256175144630442206629735705363041) := by simp only [q11EdgeS005G029082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F03LogP1 = N3.frac (52056888848796954600625) (3884302807829636530250929) := by simp only [q11EdgeS005G029082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge10 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge9.trans hBridge8
  have hInt11 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15087808302913198256175144630442206629735705363041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (52056888848796954600625 : Int) * (52056888848796954600625 : Int) * (15087808302913198256175144630442206629735705363041 : Int) = (2709919676616000721227910849295457353250390625 : Int) * 3884302807829636530250929 * 3884302807829636530250929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F03LogP1 * (q11EdgeS005G029082F03LogY ^ 2)) = N3.frac (2709919676616000721227910849295457353250390625) (15087808302913198256175144630442206629735705363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15087808302913198256175144630442206629735705363041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15087808302913198256175144630442206629735705363041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2709919676616000721227910849295457353250390625 : Int) * 15087808302913198256175144630442206629735705363041 = (2709919676616000721227910849295457353250390625 : Int) * 15087808302913198256175144630442206629735705363041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F03LogP1 * (q11EdgeS005G029082F03LogY ^ 2)) = q11EdgeS005G029082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 1 q11EdgeS005G029082F03LogP1 q11EdgeS005G029082F03LogP2 q11EdgeS005G029082F03LogP1_exact hBridge19
theorem q11EdgeS005G029082F03LogP3_exact : (q11EdgeS005G029082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F03LogP3 := by
  have hBridge1 : q11EdgeS005G029082F03LogP3 = N3.frac (141069987394766937276852523163297804199983222055792634606172119140625) (58605616155001039193328682713754544851828387550594268237975676298772515089) := by simp only [q11EdgeS005G029082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F03LogP2 = N3.frac (2709919676616000721227910849295457353250390625) (15087808302913198256175144630442206629735705363041) := by simp only [q11EdgeS005G029082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge10 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge9.trans hBridge8
  have hInt11 : (15087808302913198256175144630442206629735705363041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58605616155001039193328682713754544851828387550594268237975676298772515089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2709919676616000721227910849295457353250390625 : Int) * (52056888848796954600625 : Int) * (58605616155001039193328682713754544851828387550594268237975676298772515089 : Int) = (141069987394766937276852523163297804199983222055792634606172119140625 : Int) * 15087808302913198256175144630442206629735705363041 * 3884302807829636530250929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F03LogP2 * (q11EdgeS005G029082F03LogY ^ 2)) = N3.frac (141069987394766937276852523163297804199983222055792634606172119140625) (58605616155001039193328682713754544851828387550594268237975676298772515089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58605616155001039193328682713754544851828387550594268237975676298772515089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (58605616155001039193328682713754544851828387550594268237975676298772515089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (141069987394766937276852523163297804199983222055792634606172119140625 : Int) * 58605616155001039193328682713754544851828387550594268237975676298772515089 = (141069987394766937276852523163297804199983222055792634606172119140625 : Int) * 58605616155001039193328682713754544851828387550594268237975676298772515089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F03LogP2 * (q11EdgeS005G029082F03LogY ^ 2)) = q11EdgeS005G029082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 2 q11EdgeS005G029082F03LogP2 q11EdgeS005G029082F03LogP3 q11EdgeS005G029082F03LogP2_exact hBridge19
theorem q11EdgeS005G029082F03LogP4_exact : (q11EdgeS005G029082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F03LogP4 := by
  have hBridge1 : q11EdgeS005G029082F03LogP4 = N3.frac (7343664653710569926150869870312567574015623717227436310595755171440507361619726715087890625) (227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681) := by simp only [q11EdgeS005G029082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F03LogP3 = N3.frac (141069987394766937276852523163297804199983222055792634606172119140625) (58605616155001039193328682713754544851828387550594268237975676298772515089) := by simp only [q11EdgeS005G029082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge10 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge9.trans hBridge8
  have hInt11 : (58605616155001039193328682713754544851828387550594268237975676298772515089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (141069987394766937276852523163297804199983222055792634606172119140625 : Int) * (52056888848796954600625 : Int) * (227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681 : Int) = (7343664653710569926150869870312567574015623717227436310595755171440507361619726715087890625 : Int) * 58605616155001039193328682713754544851828387550594268237975676298772515089 * 3884302807829636530250929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F03LogP3 * (q11EdgeS005G029082F03LogY ^ 2)) = N3.frac (7343664653710569926150869870312567574015623717227436310595755171440507361619726715087890625) (227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7343664653710569926150869870312567574015623717227436310595755171440507361619726715087890625 : Int) * 227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681 = (7343664653710569926150869870312567574015623717227436310595755171440507361619726715087890625 : Int) * 227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F03LogP3 * (q11EdgeS005G029082F03LogY ^ 2)) = q11EdgeS005G029082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 3 q11EdgeS005G029082F03LogP3 q11EdgeS005G029082F03LogP4 q11EdgeS005G029082F03LogP3_exact hBridge19
theorem q11EdgeS005G029082F03LogP5_exact : (q11EdgeS005G029082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F03LogP5 := by
  have hBridge1 : q11EdgeS005G029082F03LogP5 = N3.frac (382288334621050116739589237497210207459011634697969181283755701057503139287039502801793508573750763034820556640625) (884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649) := by simp only [q11EdgeS005G029082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F03LogP4 = N3.frac (7343664653710569926150869870312567574015623717227436310595755171440507361619726715087890625) (227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681) := by simp only [q11EdgeS005G029082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge10 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge9.trans hBridge8
  have hInt11 : (227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7343664653710569926150869870312567574015623717227436310595755171440507361619726715087890625 : Int) * (52056888848796954600625 : Int) * (884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649 : Int) = (382288334621050116739589237497210207459011634697969181283755701057503139287039502801793508573750763034820556640625 : Int) * 227641959385456443666616470897554619316817481732337152422974537043571874458256425978785289608767681 * 3884302807829636530250929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F03LogP4 * (q11EdgeS005G029082F03LogY ^ 2)) = N3.frac (382288334621050116739589237497210207459011634697969181283755701057503139287039502801793508573750763034820556640625) (884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (382288334621050116739589237497210207459011634697969181283755701057503139287039502801793508573750763034820556640625 : Int) * 884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649 = (382288334621050116739589237497210207459011634697969181283755701057503139287039502801793508573750763034820556640625 : Int) * 884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F03LogP4 * (q11EdgeS005G029082F03LogY ^ 2)) = q11EdgeS005G029082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 4 q11EdgeS005G029082F03LogP4 q11EdgeS005G029082F03LogP5 q11EdgeS005G029082F03LogP4_exact hBridge19
theorem q11EdgeS005G029082F03LogP6_exact : (q11EdgeS005G029082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F03LogP6 := by
  have hBridge1 : q11EdgeS005G029082F03LogP6 = N3.frac (19900741343559702575191736454073654447680926618848131734805980899305310727812826668868335565065680395917951923379208335936069488525390625) (3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921) := by simp only [q11EdgeS005G029082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F03LogP5 = N3.frac (382288334621050116739589237497210207459011634697969181283755701057503139287039502801793508573750763034820556640625) (884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649) := by simp only [q11EdgeS005G029082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge10 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge9.trans hBridge8
  have hInt11 : (884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (382288334621050116739589237497210207459011634697969181283755701057503139287039502801793508573750763034820556640625 : Int) * (52056888848796954600625 : Int) * (3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921 : Int) = (19900741343559702575191736454073654447680926618848131734805980899305310727812826668868335565065680395917951923379208335936069488525390625 : Int) * 884230302020768544434548715716150582957244170880916333085251123327763029775987046092133360862821343119674257377225395425649 * 3884302807829636530250929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F03LogP5 * (q11EdgeS005G029082F03LogY ^ 2)) = N3.frac (19900741343559702575191736454073654447680926618848131734805980899305310727812826668868335565065680395917951923379208335936069488525390625) (3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19900741343559702575191736454073654447680926618848131734805980899305310727812826668868335565065680395917951923379208335936069488525390625 : Int) * 3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921 = (19900741343559702575191736454073654447680926618848131734805980899305310727812826668868335565065680395917951923379208335936069488525390625 : Int) * 3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F03LogP5 * (q11EdgeS005G029082F03LogY ^ 2)) = q11EdgeS005G029082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03LogY ^ 2) 5 q11EdgeS005G029082F03LogP5 q11EdgeS005G029082F03LogP6 q11EdgeS005G029082F03LogP5_exact hBridge19
def q11EdgeS005G029082F03LogPositive : QI := ⟨((2792774027575 : Rat) / 1099511627776), ((698193506895 : Rat) / 274877906944)⟩
theorem q11EdgeS005G029082F03LogPositive_exact : logPos q11EdgeS005G029082F03LogArgument q11EdgeS005G029082F03LogK = q11EdgeS005G029082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082F03LogArgument q11EdgeS005G029082F03LogK q11EdgeS005G029082F03LogDown q11EdgeS005G029082F03LogUp q11EdgeS005G029082F03LogY q11EdgeS005G029082F03LogH0 q11EdgeS005G029082F03LogP6 q11EdgeS005G029082F03LogPositive
    q11EdgeS005G029082F03LogDown_exact q11EdgeS005G029082F03LogUp_exact q11EdgeS005G029082F03LogY_exact q11EdgeS005G029082F03LogH0_exact q11EdgeS005G029082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F03LogDown = N3.frac (871351839801) (1099511627776) := by simp only [q11EdgeS005G029082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F03LogUp = N3.frac (435675919901) (549755813888) := by simp only [q11EdgeS005G029082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F03LogY = N3.frac (-228159787975) (1970863467577) := by simp only [q11EdgeS005G029082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082F03LogH0 = N3.frac (87933035848239050120407083685458033051032361393432721366878831246590557236447669981935601813907162908117369013547428138859876) (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251) := by simp only [q11EdgeS005G029082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082F03LogP6 = N3.frac (19900741343559702575191736454073654447680926618848131734805980899305310727812826668868335565065680395917951923379208335936069488525390625) (3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921) := by simp only [q11EdgeS005G029082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (871351839801 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1970863467577 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-228159787975 : Int) * 1 < (0 : Int) * 1970863467577 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G029082F03LogY) = N3.frac (228159787975) (1970863467577) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-228159787975) (1970863467577))
  have hInt18 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-228159787975 : Int) * (87933035848239050120407083685458033051032361393432721366878831246590557236447669981935601813907162908117369013547428138859876 : Int) * (172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 : Int) = (-20062782815132295952587478434362186411684085930389185264494326324737906480705002325261198989965083695449843320545816106768818166394791100 : Int) * 1970863467577 * 87538799900056085899020322855898907712767172917210716975439861209448539947822717563121202725419312968847751480345314147139251 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0) = N3.frac (-20062782815132295952587478434362186411684085930389185264494326324737906480705002325261198989965083695449843320545816106768818166394791100) (172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-20062782815132295952587478434362186411684085930389185264494326324737906480705002325261198989965083695449843320545816106768818166394791100 : Int) * (172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 : Int) = (-40125565630264591905174956868724372823368171860778370528988652649475812961410004650522397979930167390899686641091632213537636332789582200 : Int) * 1 * 172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) = N3.frac (-40125565630264591905174956868724372823368171860778370528988652649475812961410004650522397979930167390899686641091632213537636332789582200) (172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6769163623961268129781095383078811343720756677832325802348904097187241229078316782723988724435411533859994653189154257906231964283778084540991409199661167267417 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (228159787975 : Int) * (19900741343559702575191736454073654447680926618848131734805980899305310727812826668868335565065680395917951923379208335936069488525390625 : Int) * (6769163623961268129781095383078811343720756677832325802348904097187241229078316782723988724435411533859994653189154257906231964283778084540991409199661167267417 : Int) = (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375 : Int) * 1970863467577 * 3434618244907318789155663232828087963324630403225194117258436700998082508270687416142460813761287120311582692079689883751978290314966100606732677921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) = N3.frac (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375) (6769163623961268129781095383078811343720756677832325802348904097187241229078316782723988724435411533859994653189154257906231964283778084540991409199661167267417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1970863467577 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-228159787975 : Int) * (-228159787975 : Int) * (3884302807829636530250929 : Int) = (52056888848796954600625 : Int) * 1970863467577 * 1970863467577 := by decide +kernel
  have hBridge37 : (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) = N3.frac (52056888848796954600625) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G029082F03LogY ^ 2) = (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogY) := pow_two q11EdgeS005G029082F03LogY
  have hBridge39 : (q11EdgeS005G029082F03LogY ^ 2) = N3.frac (52056888848796954600625) (3884302807829636530250929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3884302807829636530250929 - (52056888848796954600625 : Int) * 1) * (3884302807829636530250929 : Int) = (3832245918980839575650304 : Int) * 1 * 3884302807829636530250929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2)) = N3.frac (3832245918980839575650304) (3884302807829636530250929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6769163623961268129781095383078811343720756677832325802348904097187241229078316782723988724435411533859994653189154257906231964283778084540991409199661167267417 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3884302807829636530250929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6678444229566585141568439211717499779515707806160711473119951720873974640174428412507724282485862525623941067313129705822813270466728357162465390891898389921792 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3832245918980839575650304 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375 : Int) * 3884302807829636530250929 * (6678444229566585141568439211717499779515707806160711473119951720873974640174428412507724282485862525623941067313129705822813270466728357162465390891898389921792 : Int) = (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375 : Int) * 6769163623961268129781095383078811343720756677832325802348904097187241229078316782723988724435411533859994653189154257906231964283778084540991409199661167267417 * (3832245918980839575650304 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))) = N3.frac (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375) (6678444229566585141568439211717499779515707806160711473119951720873974640174428412507724282485862525623941067313129705822813270466728357162465390891898389921792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6678444229566585141568439211717499779515707806160711473119951720873974640174428412507724282485862525623941067313129705822813270466728357162465390891898389921792 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3339222114783292570784219605858749889757853903080355736559975860436987320087214206253862141242931262811970533656564852911406635233364178581232695445949194960896 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375 : Int) * (3339222114783292570784219605858749889757853903080355736559975860436987320087214206253862141242931262811970533656564852911406635233364178581232695445949194960896 : Int) = (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375 : Int) * 1 * 6678444229566585141568439211717499779515707806160711473119951720873974640174428412507724282485862525623941067313129705822813270466728357162465390891898389921792 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2)))) = N3.frac (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375) (3339222114783292570784219605858749889757853903080355736559975860436987320087214206253862141242931262811970533656564852911406635233364178581232695445949194960896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G029082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G029082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G029082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G029082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((435675919901 : Int) * 1099511627776 - (871351839801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G029082F03LogUp - q11EdgeS005G029082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (871351839801 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (871351839801 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (871351839801 : Int) = (1 : Int) * 1099511627776 * (871351839801 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082F03LogUp - q11EdgeS005G029082F03LogDown) / q11EdgeS005G029082F03LogDown) = N3.frac (1) (871351839801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3339222114783292570784219605858749889757853903080355736559975860436987320087214206253862141242931262811970533656564852911406635233364178581232695445949194960896 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-40125565630264591905174956868724372823368171860778370528988652649475812961410004650522397979930167390899686641091632213537636332789582200 : Int) * 3339222114783292570784219605858749889757853903080355736559975860436987320087214206253862141242931262811970533656564852911406635233364178581232695445949194960896 - (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375 : Int) * 172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827) * (36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856 : Int) = (-8542835285237686168961506261497678432790371612582162425614148075843772537611271337877112812172021671160710572412007832626347495010199299232321186204109105799725 : Int) * 172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 * 3339222114783292570784219605858749889757853903080355736559975860436987320087214206253862141242931262811970533656564852911406635233364178581232695445949194960896 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))))) = N3.frac (-8542835285237686168961506261497678432790371612582162425614148075843772537611271337877112812172021671160710572412007832626347495010199299232321186204109105799725) (36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G029082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (17514917022045239581406791527007221597355076281492191840247981293109350452880552420040361191593286462274396834479433718693481916221144659230022263481827328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8542835285237686168961506261497678432790371612582162425614148075843772537611271337877112812172021671160710572412007832626347495010199299232321186204109105799725 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856) * (17514917022045239581406791527007221597355076281492191840247981293109350452880552420040361191593286462274396834479433718693481916221144659230022263481827328000000000000000000000 : Int) = (44488120105878084073777382009300619959451786028934588967040739022095326092163710154366497682555074508488138944869988377591252182942479932124096934691148304925890323436986250479 : Int) * 36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))))) + ((q11EdgeS005G029082F03LogK : Rat) * L2.lo)) = N3.frac (44488120105878084073777382009300619959451786028934588967040739022095326092163710154366497682555074508488138944869988377591252182942479932124096934691148304925890323436986250479) (17514917022045239581406791527007221597355076281492191840247981293109350452880552420040361191593286462274396834479433718693481916221144659230022263481827328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3339222114783292570784219605858749889757853903080355736559975860436987320087214206253862141242931262811970533656564852911406635233364178581232695445949194960896 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-40125565630264591905174956868724372823368171860778370528988652649475812961410004650522397979930167390899686641091632213537636332789582200 : Int) * 3339222114783292570784219605858749889757853903080355736559975860436987320087214206253862141242931262811970533656564852911406635233364178581232695445949194960896 + (4540548925491898371309808084333523323816295947807923375338201529747399520449267468254424975716537456081753966334443619450526187656819820404052734375 : Int) * 172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827) * (36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856 : Int) = (-8542835285137794092600684497328862654935034099458203914762373761586332103956828548427228927870424321694946748378209245366989735382287723103871150155219945643475 : Int) * 172527022718553678491725366970970988944151020329669076401001742408081362517505687787708552978550690159108286060732900801394258620542564827 * 3339222114783292570784219605858749889757853903080355736559975860436987320087214206253862141242931262811970533656564852911406635233364178581232695445949194960896 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))))) = N3.frac (-8542835285137794092600684497328862654935034099458203914762373761586332103956828548427228927870424321694946748378209245366989735382287723103871150155219945643475) (36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (871351839801 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4081271473624024253180712851605138754148488103764879233573303829422984502328817363199164839296915987881297318913579264669496998618556218265951072211715682729984 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8542835285137794092600684497328862654935034099458203914762373761586332103956828548427228927870424321694946748378209245366989735382287723103871150155219945643475 : Int) * 871351839801 + (1 : Int) * 36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856) * (4081271473624024253180712851605138754148488103764879233573303829422984502328817363199164839296915987881297318913579264669496998618556218265951072211715682729984 : Int) = (-949203920566182171583171761733950924158583955283176830333670029945615272451693992073181717119558211659672507781525240200300442633693714019289054319339777322491 : Int) * 36731443262616218278626415664446248787336392933883913102159734464806860520959356268792483553672243890931675870222213382025472987567005964393559649905441144569856 * 871351839801 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))))) + ((q11EdgeS005G029082F03LogUp - q11EdgeS005G029082F03LogDown) / q11EdgeS005G029082F03LogDown)) = N3.frac (-949203920566182171583171761733950924158583955283176830333670029945615272451693992073181717119558211659672507781525240200300442633693714019289054319339777322491) (4081271473624024253180712851605138754148488103764879233573303829422984502328817363199164839296915987881297318913579264669496998618556218265951072211715682729984) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G029082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4081271473624024253180712851605138754148488103764879233573303829422984502328817363199164839296915987881297318913579264669496998618556218265951072211715682729984 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1946101891338359953489643503000802399706119586832465760027553477012150050320061380004484576843698495808266314942159302077053546246793851025558029275758592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-949203920566182171583171761733950924158583955283176830333670029945615272451693992073181717119558211659672507781525240200300442633693714019289054319339777322491 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 4081271473624024253180712851605138754148488103764879233573303829422984502328817363199164839296915987881297318913579264669496998618556218265951072211715682729984) * (1946101891338359953489643503000802399706119586832465760027553477012150050320061380004484576843698495808266314942159302077053546246793851025558029275758592000000000000000000000 : Int) = (4943124456216201909189768389305082890069847830234293782402032391216173598119310454513110804459549310839109712235395405686146413630911106597091660184951897924572678787239093449 : Int) * 4081271473624024253180712851605138754148488103764879233573303829422984502328817363199164839296915987881297318913579264669496998618556218265951072211715682729984 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))))) + ((q11EdgeS005G029082F03LogUp - q11EdgeS005G029082F03LogDown) / q11EdgeS005G029082F03LogDown)) + ((q11EdgeS005G029082F03LogK : Rat) * L2.hi)) = N3.frac (4943124456216201909189768389305082890069847830234293782402032391216173598119310454513110804459549310839109712235395405686146413630911106597091660184951897924572678787239093449) (1946101891338359953489643503000802399706119586832465760027553477012150050320061380004484576843698495808266314942159302077053546246793851025558029275758592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17514917022045239581406791527007221597355076281492191840247981293109350452880552420040361191593286462274396834479433718693481916221144659230022263481827328000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2792774027575 : Int) * 17514917022045239581406791527007221597355076281492191840247981293109350452880552420040361191593286462274396834479433718693481916221144659230022263481827328000000000000000000000 ≤ (44488120105878084073777382009300619959451786028934588967040739022095326092163710154366497682555074508488138944869988377591252182942479932124096934691148304925890323436986250479 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (44488120105878084073777382009300619959451786028934588967040739022095326092163710154366497682555074508488138944869988377591252182942479932124096934691148304925890323436986250479 : Int) * 1099511627776 < ((2792774027575 : Int)+1) * 17514917022045239581406791527007221597355076281492191840247981293109350452880552420040361191593286462274396834479433718693481916221144659230022263481827328000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))))) + ((q11EdgeS005G029082F03LogK : Rat) * L2.lo))) = N3.frac (2792774027575) 1099511627776 := root129_rdn_cert (2792774027575 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1946101891338359953489643503000802399706119586832465760027553477012150050320061380004484576843698495808266314942159302077053546246793851025558029275758592000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2792774027580 : Int)-1) * 1946101891338359953489643503000802399706119586832465760027553477012150050320061380004484576843698495808266314942159302077053546246793851025558029275758592000000000000000000000 < (4943124456216201909189768389305082890069847830234293782402032391216173598119310454513110804459549310839109712235395405686146413630911106597091660184951897924572678787239093449 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4943124456216201909189768389305082890069847830234293782402032391216173598119310454513110804459549310839109712235395405686146413630911106597091660184951897924572678787239093449 : Int) * 1099511627776 ≤ (2792774027580 : Int) * 1946101891338359953489643503000802399706119586832465760027553477012150050320061380004484576843698495808266314942159302077053546246793851025558029275758592000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))))) + ((q11EdgeS005G029082F03LogUp - q11EdgeS005G029082F03LogDown) / q11EdgeS005G029082F03LogDown)) + ((q11EdgeS005G029082F03LogK : Rat) * L2.hi))) = N3.frac (2792774027580) 1099511627776 := root129_rup_cert (2792774027580 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G029082F03LogPositive.lo = N3.frac (2792774027575) (1099511627776) := by simp only [q11EdgeS005G029082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G029082F03LogPositive.hi = N3.frac (698193506895) (274877906944) := by simp only [q11EdgeS005G029082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2792774027575 : Int) * 1099511627776 = (2792774027575 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))))) + ((q11EdgeS005G029082F03LogK : Rat) * L2.lo))) = q11EdgeS005G029082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2792774027580 : Int) * 274877906944 = (698193506895 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G029082F03LogY * q11EdgeS005G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082F03LogY) * q11EdgeS005G029082F03LogP6) / ((1 : Rat) - (q11EdgeS005G029082F03LogY ^ 2))))) + ((q11EdgeS005G029082F03LogUp - q11EdgeS005G029082F03LogDown) / q11EdgeS005G029082F03LogDown)) + ((q11EdgeS005G029082F03LogK : Rat) * L2.hi))) = q11EdgeS005G029082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G029082F03LogValue : QI := ⟨((2792774027575 : Rat) / 1099511627776), ((698193506895 : Rat) / 274877906944)⟩
theorem q11EdgeS005G029082F03LogValue_exact : logI q11EdgeS005G029082F03LogArgument = q11EdgeS005G029082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082F03LogArgument q11EdgeS005G029082F03LogK q11EdgeS005G029082F03LogPositive q11EdgeS005G029082F03LogValue q11EdgeS005G029082F03LogK_exact q11EdgeS005G029082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F03LogArgument = N3.frac (46955713370579295504840672892419488121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (46955713370579295504840672892419488121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F03LogPositive.lo = N3.frac (2792774027575) (1099511627776) := by simp only [q11EdgeS005G029082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082F03LogPositive.hi = N3.frac (698193506895) (274877906944) := by simp only [q11EdgeS005G029082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082F03LogValue.lo = N3.frac (2792774027575) (1099511627776) := by simp only [q11EdgeS005G029082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082F03LogValue.hi = N3.frac (698193506895) (274877906944) := by simp only [q11EdgeS005G029082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2792774027575 : Int) * 1099511627776 = (2792774027575 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082F03LogPositive.lo = q11EdgeS005G029082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (698193506895 : Int) * 274877906944 = (698193506895 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082F03LogPositive.hi = q11EdgeS005G029082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082F03AtanMagnitude : Rat := ((2255270551890370087 : Rat) / 362016882750000000)
def q11EdgeS005G029082F03AtanReduced : Rat := ((362016882750000000 : Rat) / 2255270551890370087)
def q11EdgeS005G029082F03AtanRatio : Rat := ((-807203020890370087 : Rat) / 9383099090311480348)
def q11EdgeS005G029082F03AtanDown : Rat := ((-94588056559 : Rat) / 1099511627776)
def q11EdgeS005G029082F03AtanUp : Rat := ((-47294028279 : Rat) / 549755813888)
def q11EdgeS005G029082F03AtanIndex : Nat := 1
theorem q11EdgeS005G029082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082F03AtanArgument = q11EdgeS005G029082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082F03AtanArgument = N3.frac (2255270551890370087) (362016882750000000) := by simp only [q11EdgeS005G029082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 362016882750000000 ≤ (2255270551890370087 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G029082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082F03AtanMagnitude = N3.frac (2255270551890370087) (362016882750000000) := by simp only [q11EdgeS005G029082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2255270551890370087 : Int) * 362016882750000000 = (2255270551890370087 : Int) * 362016882750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082F03AtanArgument = q11EdgeS005G029082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082F03AtanMagnitude = q11EdgeS005G029082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G029082F03AtanMagnitude = N3.frac (2255270551890370087) (362016882750000000) := by simp only [q11EdgeS005G029082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 362016882750000000 < (2255270551890370087 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 362016882750000000 * (2255270551890370087 : Int) = (362016882750000000 : Int) * 1 * (2255270551890370087 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082F03AtanMagnitude) = N3.frac (362016882750000000) (2255270551890370087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082F03AtanReduced = N3.frac (362016882750000000) (2255270551890370087) := by simp only [q11EdgeS005G029082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (362016882750000000 : Int) * 2255270551890370087 = (362016882750000000 : Int) * 2255270551890370087 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082F03AtanMagnitude) = q11EdgeS005G029082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082F03AtanIndex_exact : atIdx q11EdgeS005G029082F03AtanReduced = q11EdgeS005G029082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G029082F03AtanReduced = N3.frac (362016882750000000) (2255270551890370087) := by simp only [q11EdgeS005G029082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2255270551890370087 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2255270551890370087 ≤ (362016882750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2255270551890370087 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (362016882750000000 : Int) * 8 < (3 : Int) * 2255270551890370087 := by decide +kernel
  have hBridge25 : q11EdgeS005G029082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G029082F03AtanIndex]
theorem q11EdgeS005G029082F03AtanRatio_exact : (q11EdgeS005G029082F03AtanReduced - (q11EdgeS005G029082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082F03AtanReduced * ((q11EdgeS005G029082F03AtanIndex : Rat) / 4)) = q11EdgeS005G029082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G029082F03AtanReduced = N3.frac (362016882750000000) (2255270551890370087) := by simp only [q11EdgeS005G029082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G029082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G029082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G029082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9021082207561480348 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((362016882750000000 : Int) * 4 - (1 : Int) * 2255270551890370087) * (9021082207561480348 : Int) = (-807203020890370087 : Int) * 2255270551890370087 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082F03AtanReduced - ((q11EdgeS005G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-807203020890370087) (9021082207561480348) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (362016882750000000 : Int) * (1 : Int) * (2255270551890370087 : Int) = (90504220687500000 : Int) * 2255270551890370087 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F03AtanReduced * ((q11EdgeS005G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (90504220687500000) (2255270551890370087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2255270551890370087 + (90504220687500000 : Int) * 1) * (2255270551890370087 : Int) = (2345774772577870087 : Int) * 1 * 2255270551890370087 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082F03AtanReduced * ((q11EdgeS005G029082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2345774772577870087) (2255270551890370087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9021082207561480348 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2255270551890370087 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9383099090311480348 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2345774772577870087 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-807203020890370087 : Int) * 2255270551890370087 * (9383099090311480348 : Int) = (-807203020890370087 : Int) * 9021082207561480348 * (2345774772577870087 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082F03AtanReduced - ((q11EdgeS005G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F03AtanReduced * ((q11EdgeS005G029082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-807203020890370087) (9383099090311480348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082F03AtanRatio = N3.frac (-807203020890370087) (9383099090311480348) := by simp only [q11EdgeS005G029082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (9383099090311480348 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (9383099090311480348 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-807203020890370087 : Int) * 9383099090311480348 = (-807203020890370087 : Int) * 9383099090311480348 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082F03AtanReduced - ((q11EdgeS005G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F03AtanReduced * ((q11EdgeS005G029082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082F03AtanDown_exact : rdn q11EdgeS005G029082F03AtanRatio = q11EdgeS005G029082F03AtanDown := by
  have hBridge1 : q11EdgeS005G029082F03AtanRatio = N3.frac (-807203020890370087) (9383099090311480348) := by simp only [q11EdgeS005G029082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9383099090311480348 : Nat) := by decide +kernel
  have hInt3 : (-94588056559 : Int) * 9383099090311480348 ≤ (-807203020890370087 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-807203020890370087 : Int) * 1099511627776 < ((-94588056559 : Int)+1) * 9383099090311480348 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082F03AtanRatio) = N3.frac (-94588056559) 1099511627776 := root129_rdn_cert (-94588056559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-94588056559 : Int) * 1099511627776 = (-94588056559 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082F03AtanRatio) = q11EdgeS005G029082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082F03AtanUp_exact : rup q11EdgeS005G029082F03AtanRatio = q11EdgeS005G029082F03AtanUp := by
  have hBridge1 : q11EdgeS005G029082F03AtanRatio = N3.frac (-807203020890370087) (9383099090311480348) := by simp only [q11EdgeS005G029082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9383099090311480348 : Nat) := by decide +kernel
  have hInt3 : ((-94588056558 : Int)-1) * 9383099090311480348 < (-807203020890370087 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-807203020890370087 : Int) * 1099511627776 ≤ (-94588056558 : Int) * 9383099090311480348 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082F03AtanRatio) = N3.frac (-94588056558) 1099511627776 := root129_rup_cert (-94588056558 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F03AtanUp = N3.frac (-47294028279) (549755813888) := by simp only [q11EdgeS005G029082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-94588056558 : Int) * 549755813888 = (-47294028279 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082F03AtanRatio) = q11EdgeS005G029082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082F03AtanH0 : Rat := ((8925520738828039898766452377206070156130230507089485769744572873034870389218257601596404659022042334788540712563886550332133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G029082F03AtanH1 : Rat := ((2456167795942868369845485503053704117319671662325039485133344161200646758863186664318344084422505147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G029082F03AtanH2 : Rat := ((1217989471825122859577808720782708518677961728873132255708831866422008003493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G029082F03AtanH3 : Rat := ((143860862359206303389712202996591159867360621369855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G029082F03AtanH4 : Rat := ((13217661911768443675483607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G029082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F03AtanP1 : Rat := ((8946900443608582920481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G029082F03AtanP2 : Rat := ((80047027547843457851077758517267183169271361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G029082F03AtanP3 : Rat := ((716172786277349090543349057238003314898377818318248457254173644641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G029082F03AtanP4 : Rat := ((6407526619245209424889620940487944882884267091574924507592901610849805162744919654792321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G029082F03AtanP5 : Rat := ((57327502752158767792172722870221462631864039753341480421992395712425524338782072537653958529857412061712426401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G029082F03AtanP6 : Rat := ((512903459804261537814915614210451431665877561660687727799810833175827440794598355089898075907056341624039536174733379504089348018881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G029082F03AtanH6_exact : hsum (-q11EdgeS005G029082F03AtanDown ^ 2) 6 0 = q11EdgeS005G029082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge8 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (-8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082F03AtanH5_exact : hsum (-q11EdgeS005G029082F03AtanDown ^ 2) 5 1 = q11EdgeS005G029082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge8 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (-8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8946900443608582920481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH6)) = q11EdgeS005G029082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F03AtanDown ^ 2) 5 0 q11EdgeS005G029082F03AtanH6 q11EdgeS005G029082F03AtanH5 q11EdgeS005G029082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cfa8ec1e62f951b4 : q11EdgeS005G029082F03AtanH4 = N3.frac (13217661911768443675483607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanH4_exact : hsum (-q11EdgeS005G029082F03AtanDown ^ 2) 4 2 = q11EdgeS005G029082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge8 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (-8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F03AtanH4 = N3.frac (13217661911768443675483607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfa8ec1e62f951b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8946900443608582920481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8946900443608582920481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH5) = N3.frac (-8946900443608582920481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8946900443608582920481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13217661911768443675483607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH5)) = N3.frac (13217661911768443675483607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13217661911768443675483607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13217661911768443675483607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH5)) = q11EdgeS005G029082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F03AtanDown ^ 2) 4 1 q11EdgeS005G029082F03AtanH5 q11EdgeS005G029082F03AtanH4 q11EdgeS005G029082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd3d9d6f195c449f : q11EdgeS005G029082F03AtanH3 = N3.frac (143860862359206303389712202996591159867360621369855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanH3_exact : hsum (-q11EdgeS005G029082F03AtanDown ^ 2) 3 3 = q11EdgeS005G029082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge8 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (-8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F03AtanH3 = N3.frac (143860862359206303389712202996591159867360621369855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd3d9d6f195c449f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F03AtanH4 = N3.frac (13217661911768443675483607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfa8ec1e62f951b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8946900443608582920481 : Int) * (13217661911768443675483607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-118257105221869358921799348902979868368100054967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH4) = N3.frac (-118257105221869358921799348902979868368100054967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-118257105221869358921799348902979868368100054967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143860862359206303389712202996591159867360621369855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH4)) = N3.frac (143860862359206303389712202996591159867360621369855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143860862359206303389712202996591159867360621369855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143860862359206303389712202996591159867360621369855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH4)) = q11EdgeS005G029082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F03AtanDown ^ 2) 3 2 q11EdgeS005G029082F03AtanH4 q11EdgeS005G029082F03AtanH3 q11EdgeS005G029082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af21c783a938f5cc : q11EdgeS005G029082F03AtanH2 = N3.frac (1217989471825122859577808720782708518677961728873132255708831866422008003493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanH2_exact : hsum (-q11EdgeS005G029082F03AtanDown ^ 2) 2 4 = q11EdgeS005G029082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge8 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (-8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F03AtanH2 = N3.frac (1217989471825122859577808720782708518677961728873132255708831866422008003493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af21c783a938f5cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F03AtanH3 = N3.frac (143860862359206303389712202996591159867360621369855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd3d9d6f195c449f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8946900443608582920481 : Int) * (143860862359206303389712202996591159867360621369855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1287108813259496164683289446426802558096922332334336453888246214755500255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH3) = N3.frac (-1287108813259496164683289446426802558096922332334336453888246214755500255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1287108813259496164683289446426802558096922332334336453888246214755500255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217989471825122859577808720782708518677961728873132255708831866422008003493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH3)) = N3.frac (1217989471825122859577808720782708518677961728873132255708831866422008003493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217989471825122859577808720782708518677961728873132255708831866422008003493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217989471825122859577808720782708518677961728873132255708831866422008003493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH3)) = q11EdgeS005G029082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F03AtanDown ^ 2) 2 3 q11EdgeS005G029082F03AtanH3 q11EdgeS005G029082F03AtanH2 q11EdgeS005G029082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f605ae250032fc3 : q11EdgeS005G029082F03AtanH1 = N3.frac (2456167795942868369845485503053704117319671662325039485133344161200646758863186664318344084422505147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanH1_exact : hsum (-q11EdgeS005G029082F03AtanDown ^ 2) 1 5 = q11EdgeS005G029082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge8 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (-8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F03AtanH1 = N3.frac (2456167795942868369845485503053704117319671662325039485133344161200646758863186664318344084422505147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f605ae250032fc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F03AtanH2 = N3.frac (1217989471825122859577808720782708518677961728873132255708831866422008003493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af21c783a938f5cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8946900443608582920481 : Int) * (1217989471825122859577808720782708518677961728873132255708831866422008003493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10897230545782775320764567572128575046452060996894464155488895834017024413453170958177125989240133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH2) = N3.frac (-10897230545782775320764567572128575046452060996894464155488895834017024413453170958177125989240133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10897230545782775320764567572128575046452060996894464155488895834017024413453170958177125989240133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456167795942868369845485503053704117319671662325039485133344161200646758863186664318344084422505147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH2)) = N3.frac (2456167795942868369845485503053704117319671662325039485133344161200646758863186664318344084422505147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456167795942868369845485503053704117319671662325039485133344161200646758863186664318344084422505147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456167795942868369845485503053704117319671662325039485133344161200646758863186664318344084422505147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH2)) = q11EdgeS005G029082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F03AtanDown ^ 2) 1 4 q11EdgeS005G029082F03AtanH2 q11EdgeS005G029082F03AtanH1 q11EdgeS005G029082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a54d6fa5c14bf9f : q11EdgeS005G029082F03AtanH0 = N3.frac (8925520738828039898766452377206070156130230507089485769744572873034870389218257601596404659022042334788540712563886550332133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanH0_exact : hsum (-q11EdgeS005G029082F03AtanDown ^ 2) 0 6 = q11EdgeS005G029082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge8 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (-8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F03AtanH0 = N3.frac (8925520738828039898766452377206070156130230507089485769744572873034870389218257601596404659022042334788540712563886550332133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a54d6fa5c14bf9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F03AtanH1 = N3.frac (2456167795942868369845485503053704117319671662325039485133344161200646758863186664318344084422505147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f605ae250032fc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8946900443608582920481 : Int) * (2456167795942868369845485503053704117319671662325039485133344161200646758863186664318344084422505147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21975088743098364391307553784365988422200065063773702213661797378473621070097137795316490093635251136863778321683514215707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH1) = N3.frac (-21975088743098364391307553784365988422200065063773702213661797378473621070097137795316490093635251136863778321683514215707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21975088743098364391307553784365988422200065063773702213661797378473621070097137795316490093635251136863778321683514215707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925520738828039898766452377206070156130230507089485769744572873034870389218257601596404659022042334788540712563886550332133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH1)) = N3.frac (8925520738828039898766452377206070156130230507089485769744572873034870389218257601596404659022042334788540712563886550332133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8925520738828039898766452377206070156130230507089485769744572873034870389218257601596404659022042334788540712563886550332133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925520738828039898766452377206070156130230507089485769744572873034870389218257601596404659022042334788540712563886550332133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F03AtanDown ^ 2)) * q11EdgeS005G029082F03AtanH1)) = q11EdgeS005G029082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F03AtanDown ^ 2) 0 5 q11EdgeS005G029082F03AtanH1 q11EdgeS005G029082F03AtanH0 q11EdgeS005G029082F03AtanH1_exact hBridge33
theorem q11EdgeS005G029082F03AtanP0_exact : (q11EdgeS005G029082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G029082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f2acd3a8629d683e : q11EdgeS005G029082F03AtanP1 = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanP1_exact : (q11EdgeS005G029082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G029082F03AtanP1 = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2acd3a8629d683e
  have hBridge2 : q11EdgeS005G029082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge10 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8946900443608582920481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F03AtanP0 * (q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8946900443608582920481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8946900443608582920481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F03AtanP0 * (q11EdgeS005G029082F03AtanDown ^ 2)) = q11EdgeS005G029082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03AtanDown ^ 2) 0 q11EdgeS005G029082F03AtanP0 q11EdgeS005G029082F03AtanP1 q11EdgeS005G029082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d21e4f07e65f4a28 : q11EdgeS005G029082F03AtanP2 = N3.frac (80047027547843457851077758517267183169271361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanP2_exact : (q11EdgeS005G029082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G029082F03AtanP2 = N3.frac (80047027547843457851077758517267183169271361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d21e4f07e65f4a28
  have hBridge2 : q11EdgeS005G029082F03AtanP1 = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2acd3a8629d683e
  have hBridge3 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge10 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8946900443608582920481 : Int) * (8946900443608582920481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (80047027547843457851077758517267183169271361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F03AtanP1 * (q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (80047027547843457851077758517267183169271361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80047027547843457851077758517267183169271361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (80047027547843457851077758517267183169271361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F03AtanP1 * (q11EdgeS005G029082F03AtanDown ^ 2)) = q11EdgeS005G029082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03AtanDown ^ 2) 1 q11EdgeS005G029082F03AtanP1 q11EdgeS005G029082F03AtanP2 q11EdgeS005G029082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_556bbbc29697162d : q11EdgeS005G029082F03AtanP3 = N3.frac (716172786277349090543349057238003314898377818318248457254173644641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanP3_exact : (q11EdgeS005G029082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G029082F03AtanP3 = N3.frac (716172786277349090543349057238003314898377818318248457254173644641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_556bbbc29697162d
  have hBridge2 : q11EdgeS005G029082F03AtanP2 = N3.frac (80047027547843457851077758517267183169271361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d21e4f07e65f4a28
  have hBridge3 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge10 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80047027547843457851077758517267183169271361 : Int) * (8946900443608582920481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (716172786277349090543349057238003314898377818318248457254173644641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F03AtanP2 * (q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (716172786277349090543349057238003314898377818318248457254173644641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (716172786277349090543349057238003314898377818318248457254173644641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (716172786277349090543349057238003314898377818318248457254173644641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F03AtanP2 * (q11EdgeS005G029082F03AtanDown ^ 2)) = q11EdgeS005G029082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03AtanDown ^ 2) 2 q11EdgeS005G029082F03AtanP2 q11EdgeS005G029082F03AtanP3 q11EdgeS005G029082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b882ec42a093c81 : q11EdgeS005G029082F03AtanP4 = N3.frac (6407526619245209424889620940487944882884267091574924507592901610849805162744919654792321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanP4_exact : (q11EdgeS005G029082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G029082F03AtanP4 = N3.frac (6407526619245209424889620940487944882884267091574924507592901610849805162744919654792321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b882ec42a093c81
  have hBridge2 : q11EdgeS005G029082F03AtanP3 = N3.frac (716172786277349090543349057238003314898377818318248457254173644641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_556bbbc29697162d
  have hBridge3 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge10 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (716172786277349090543349057238003314898377818318248457254173644641 : Int) * (8946900443608582920481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6407526619245209424889620940487944882884267091574924507592901610849805162744919654792321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F03AtanP3 * (q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (6407526619245209424889620940487944882884267091574924507592901610849805162744919654792321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6407526619245209424889620940487944882884267091574924507592901610849805162744919654792321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6407526619245209424889620940487944882884267091574924507592901610849805162744919654792321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F03AtanP3 * (q11EdgeS005G029082F03AtanDown ^ 2)) = q11EdgeS005G029082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03AtanDown ^ 2) 3 q11EdgeS005G029082F03AtanP3 q11EdgeS005G029082F03AtanP4 q11EdgeS005G029082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44a1c9b3366f69b1 : q11EdgeS005G029082F03AtanP5 = N3.frac (57327502752158767792172722870221462631864039753341480421992395712425524338782072537653958529857412061712426401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanP5_exact : (q11EdgeS005G029082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G029082F03AtanP5 = N3.frac (57327502752158767792172722870221462631864039753341480421992395712425524338782072537653958529857412061712426401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44a1c9b3366f69b1
  have hBridge2 : q11EdgeS005G029082F03AtanP4 = N3.frac (6407526619245209424889620940487944882884267091574924507592901610849805162744919654792321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b882ec42a093c81
  have hBridge3 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge10 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6407526619245209424889620940487944882884267091574924507592901610849805162744919654792321 : Int) * (8946900443608582920481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (57327502752158767792172722870221462631864039753341480421992395712425524338782072537653958529857412061712426401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F03AtanP4 * (q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (57327502752158767792172722870221462631864039753341480421992395712425524338782072537653958529857412061712426401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57327502752158767792172722870221462631864039753341480421992395712425524338782072537653958529857412061712426401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (57327502752158767792172722870221462631864039753341480421992395712425524338782072537653958529857412061712426401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F03AtanP4 * (q11EdgeS005G029082F03AtanDown ^ 2)) = q11EdgeS005G029082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03AtanDown ^ 2) 4 q11EdgeS005G029082F03AtanP4 q11EdgeS005G029082F03AtanP5 q11EdgeS005G029082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea1f0df9bfb9cc5a : q11EdgeS005G029082F03AtanP6 = N3.frac (512903459804261537814915614210451431665877561660687727799810833175827440794598355089898075907056341624039536174733379504089348018881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanP6_exact : (q11EdgeS005G029082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G029082F03AtanP6 = N3.frac (512903459804261537814915614210451431665877561660687727799810833175827440794598355089898075907056341624039536174733379504089348018881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea1f0df9bfb9cc5a
  have hBridge2 : q11EdgeS005G029082F03AtanP5 = N3.frac (57327502752158767792172722870221462631864039753341480421992395712425524338782072537653958529857412061712426401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44a1c9b3366f69b1
  have hBridge3 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94588056559 : Int) * (-94588056559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8946900443608582920481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F03AtanDown ^ 2) = (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanDown) := pow_two q11EdgeS005G029082F03AtanDown
  have hBridge10 : (q11EdgeS005G029082F03AtanDown ^ 2) = N3.frac (8946900443608582920481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57327502752158767792172722870221462631864039753341480421992395712425524338782072537653958529857412061712426401 : Int) * (8946900443608582920481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (512903459804261537814915614210451431665877561660687727799810833175827440794598355089898075907056341624039536174733379504089348018881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F03AtanP5 * (q11EdgeS005G029082F03AtanDown ^ 2)) = N3.frac (512903459804261537814915614210451431665877561660687727799810833175827440794598355089898075907056341624039536174733379504089348018881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (512903459804261537814915614210451431665877561660687727799810833175827440794598355089898075907056341624039536174733379504089348018881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (512903459804261537814915614210451431665877561660687727799810833175827440794598355089898075907056341624039536174733379504089348018881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F03AtanP5 * (q11EdgeS005G029082F03AtanDown ^ 2)) = q11EdgeS005G029082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F03AtanDown ^ 2) 5 q11EdgeS005G029082F03AtanP5 q11EdgeS005G029082F03AtanP6 q11EdgeS005G029082F03AtanP5_exact hBridge19
def q11EdgeS005G029082F03AtanSeries : QI := ⟨((-13268226333475482935683223382911057087055667023557339530550500190447177668739540594291689618149798148013717416922815822364139582017406997104221491846557003749671 : Rat) / (45045 * 2 ^ 520)), ((-13268226333334527566461885175993755145540775947014152898779934945081232661166450427285192055198206343303219668573073089708272908383749106398416109535083881752281 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G029082F03AtanShifted : QI := ⟨((2346850778562436371234546850012250310938111966008009865226058499547139060872296401426940151322374949423218798832460689027321228777420707248297672390836809512139200373090784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2346850778575878922802631854582055957465044758484454871524358952586394222132831047797399741819176251529919547978286833539957316765347871894073232985483297531884778862811441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G029082F03AtanPositive : QI := ⟨((20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G029082F03AtanValue : QI := ⟨((97006730337 : Rat) / 68719476736), ((776053842697 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b0e31dd502c18270 : q11EdgeS005G029082F03AtanSeries.lo = N3.frac (-13268226333475482935683223382911057087055667023557339530550500190447177668739540594291689618149798148013717416922815822364139582017406997104221491846557003749671) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24dc96c768a96b41 : q11EdgeS005G029082F03AtanSeries.hi = N3.frac (-13268226333334527566461885175993755145540775947014152898779934945081232661166450427285192055198206343303219668573073089708272908383749106398416109535083881752281) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanSeries_exact : atser q11EdgeS005G029082F03AtanRatio = q11EdgeS005G029082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082F03AtanRatio q11EdgeS005G029082F03AtanDown q11EdgeS005G029082F03AtanUp q11EdgeS005G029082F03AtanH0 q11EdgeS005G029082F03AtanP6 q11EdgeS005G029082F03AtanSeries
    q11EdgeS005G029082F03AtanDown_exact q11EdgeS005G029082F03AtanUp_exact q11EdgeS005G029082F03AtanH0_exact q11EdgeS005G029082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F03AtanDown = N3.frac (-94588056559) (1099511627776) := by simp only [q11EdgeS005G029082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F03AtanUp = N3.frac (-47294028279) (549755813888) := by simp only [q11EdgeS005G029082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F03AtanH0 = N3.frac (8925520738828039898766452377206070156130230507089485769744572873034870389218257601596404659022042334788540712563886550332133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a54d6fa5c14bf9f
  have hBridge7 : q11EdgeS005G029082F03AtanP6 = N3.frac (512903459804261537814915614210451431665877561660687727799810833175827440794598355089898075907056341624039536174733379504089348018881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea1f0df9bfb9cc5a
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-94588056559 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-94588056559 : Int) * (8925520738828039898766452377206070156130230507089485769744572873034870389218257601596404659022042334788540712563886550332133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-844247660462794105319629831786947766326168203774287530462825309897919446354610893815232412578628049990670902225067062923675196439110347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanH0) = N3.frac (-844247660462794105319629831786947766326168203774287530462825309897919446354610893815232412578628049990670902225067062923675196439110347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G029082F03AtanDown) = N3.frac (94588056559) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-94588056559) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (94588056559 : Int) * (512903459804261537814915614210451431665877561660687727799810833175827440794598355089898075907056341624039536174733379504089348018881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (48514541465272273408065555390750404147334550392730140763965703717936079561503693112931644733441920468734277561747807407278014622199350627890479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G029082F03AtanDown) * q11EdgeS005G029082F03AtanP6) = N3.frac (48514541465272273408065555390750404147334550392730140763965703717936079561503693112931644733441920468734277561747807407278014622199350627890479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (48514541465272273408065555390750404147334550392730140763965703717936079561503693112931644733441920468734277561747807407278014622199350627890479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (48514541465272273408065555390750404147334550392730140763965703717936079561503693112931644733441920468734277561747807407278014622199350627890479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G029082F03AtanDown) * q11EdgeS005G029082F03AtanP6) / (13 : Rat)) = N3.frac (48514541465272273408065555390750404147334550392730140763965703717936079561503693112931644733441920468734277561747807407278014622199350627890479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-844247660462794105319629831786947766326168203774287530462825309897919446354610893815232412578628049990670902225067062923675196439110347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (48514541465272273408065555390750404147334550392730140763965703717936079561503693112931644733441920468734277561747807407278014622199350627890479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13268226333475482935683223382911057087055667023557339530550500190447177668739540594291689618149798148013717416922815822364139582017406997104221491846557003749671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanH0) - (((-q11EdgeS005G029082F03AtanDown) * q11EdgeS005G029082F03AtanP6) / (13 : Rat))) = N3.frac (-13268226333475482935683223382911057087055667023557339530550500190447177668739540594291689618149798148013717416922815822364139582017406997104221491846557003749671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-844247660462794105319629831786947766326168203774287530462825309897919446354610893815232412578628049990670902225067062923675196439110347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (48514541465272273408065555390750404147334550392730140763965703717936079561503693112931644733441920468734277561747807407278014622199350627890479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13268226333475146729910869046056339192756809123256598502116278570571683386412775297260328397556525531715714664413967493820636669712074560462889650346705722730201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanH0) + (((-q11EdgeS005G029082F03AtanDown) * q11EdgeS005G029082F03AtanP6) / (13 : Rat))) = N3.frac (-13268226333475146729910869046056339192756809123256598502116278570571683386412775297260328397556525531715714664413967493820636669712074560462889650346705722730201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-47294028279 : Int) * 1099511627776 - (-94588056559 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G029082F03AtanUp - q11EdgeS005G029082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13268226333475146729910869046056339192756809123256598502116278570571683386412775297260328397556525531715714664413967493820636669712074560462889650346705722730201 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13268226333334527566461885175993755145540775947014152898779934945081232661166450427285192055198206343303219668573073089708272908383749106398416109535083881752281 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanH0) + (((-q11EdgeS005G029082F03AtanDown) * q11EdgeS005G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F03AtanUp - q11EdgeS005G029082F03AtanDown)) = N3.frac (-13268226333334527566461885175993755145540775947014152898779934945081232661166450427285192055198206343303219668573073089708272908383749106398416109535083881752281) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G029082F03AtanSeries.lo = N3.frac (-13268226333475482935683223382911057087055667023557339530550500190447177668739540594291689618149798148013717416922815822364139582017406997104221491846557003749671) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0e31dd502c18270
  have hBridge53 : q11EdgeS005G029082F03AtanSeries.hi = N3.frac (-13268226333334527566461885175993755145540775947014152898779934945081232661166450427285192055198206343303219668573073089708272908383749106398416109535083881752281) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24dc96c768a96b41
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13268226333475482935683223382911057087055667023557339530550500190447177668739540594291689618149798148013717416922815822364139582017406997104221491846557003749671 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13268226333475482935683223382911057087055667023557339530550500190447177668739540594291689618149798148013717416922815822364139582017406997104221491846557003749671 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanH0) - (((-q11EdgeS005G029082F03AtanDown) * q11EdgeS005G029082F03AtanP6) / (13 : Rat))) = q11EdgeS005G029082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13268226333334527566461885175993755145540775947014152898779934945081232661166450427285192055198206343303219668573073089708272908383749106398416109535083881752281 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13268226333334527566461885175993755145540775947014152898779934945081232661166450427285192055198206343303219668573073089708272908383749106398416109535083881752281 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G029082F03AtanDown * q11EdgeS005G029082F03AtanH0) + (((-q11EdgeS005G029082F03AtanDown) * q11EdgeS005G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F03AtanUp - q11EdgeS005G029082F03AtanDown)) = q11EdgeS005G029082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8889f09526034b4a : q11EdgeS005G029082F03AtanShifted.lo = N3.frac (2346850778562436371234546850012250310938111966008009865226058499547139060872296401426940151322374949423218798832460689027321228777420707248297672390836809512139200373090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c27aa38b2a22a491 : q11EdgeS005G029082F03AtanShifted.hi = N3.frac (2346850778575878922802631854582055957465044758484454871524358952586394222132831047797399741819176251529919547978286833539957316765347871894073232985483297531884778862811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanShifted_exact : atanS q11EdgeS005G029082F03AtanReduced = q11EdgeS005G029082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082F03AtanReduced q11EdgeS005G029082F03AtanRatio q11EdgeS005G029082F03AtanIndex q11EdgeS005G029082F03AtanSeries q11EdgeS005G029082F03AtanShifted
    q11EdgeS005G029082F03AtanIndex_exact q11EdgeS005G029082F03AtanRatio_exact q11EdgeS005G029082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082F03AtanSeries.lo = N3.frac (-13268226333475482935683223382911057087055667023557339530550500190447177668739540594291689618149798148013717416922815822364139582017406997104221491846557003749671) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0e31dd502c18270
  have hBridge9 : q11EdgeS005G029082F03AtanSeries.hi = N3.frac (-13268226333334527566461885175993755145540775947014152898779934945081232661166450427285192055198206343303219668573073089708272908383749106398416109535083881752281) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24dc96c768a96b41
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13268226333475482935683223382911057087055667023557339530550500190447177668739540594291689618149798148013717416922815822364139582017406997104221491846557003749671 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2346850778562436371234546850012250310938111966008009865226058499547139060872296401426940151322374949423218798832460689027321228777420707248297672390836809512139200373090784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G029082F03AtanSeries.lo) = N3.frac (2346850778562436371234546850012250310938111966008009865226058499547139060872296401426940151322374949423218798832460689027321228777420707248297672390836809512139200373090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13268226333334527566461885175993755145540775947014152898779934945081232661166450427285192055198206343303219668573073089708272908383749106398416109535083881752281 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2346850778575878922802631854582055957465044758484454871524358952586394222132831047797399741819176251529919547978286833539957316765347871894073232985483297531884778862811441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G029082F03AtanSeries.hi) = N3.frac (2346850778575878922802631854582055957465044758484454871524358952586394222132831047797399741819176251529919547978286833539957316765347871894073232985483297531884778862811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082F03AtanShifted.lo = N3.frac (2346850778562436371234546850012250310938111966008009865226058499547139060872296401426940151322374949423218798832460689027321228777420707248297672390836809512139200373090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8889f09526034b4a
  have hBridge21 : q11EdgeS005G029082F03AtanShifted.hi = N3.frac (2346850778575878922802631854582055957465044758484454871524358952586394222132831047797399741819176251529919547978286833539957316765347871894073232985483297531884778862811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c27aa38b2a22a491
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2346850778562436371234546850012250310938111966008009865226058499547139060872296401426940151322374949423218798832460689027321228777420707248297672390836809512139200373090784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2346850778562436371234546850012250310938111966008009865226058499547139060872296401426940151322374949423218798832460689027321228777420707248297672390836809512139200373090784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G029082F03AtanSeries.lo) = q11EdgeS005G029082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2346850778575878922802631854582055957465044758484454871524358952586394222132831047797399741819176251529919547978286833539957316765347871894073232985483297531884778862811441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2346850778575878922802631854582055957465044758484454871524358952586394222132831047797399741819176251529919547978286833539957316765347871894073232985483297531884778862811441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G029082F03AtanSeries.hi) = q11EdgeS005G029082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fc1716efdd838e39 : q11EdgeS005G029082F03AtanPositive.lo = N3.frac (20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b95a1afda3b0314 : q11EdgeS005G029082F03AtanPositive.hi = N3.frac (20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F03AtanPositive_exact : atanP q11EdgeS005G029082F03AtanMagnitude = q11EdgeS005G029082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082F03AtanMagnitude q11EdgeS005G029082F03AtanReduced q11EdgeS005G029082F03AtanShifted q11EdgeS005G029082F03AtanPositive
    q11EdgeS005G029082F03AtanReduced_exact q11EdgeS005G029082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F03AtanMagnitude = N3.frac (2255270551890370087) (362016882750000000) := by simp only [q11EdgeS005G029082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 362016882750000000 < (2255270551890370087 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082F03AtanShifted.lo = N3.frac (2346850778562436371234546850012250310938111966008009865226058499547139060872296401426940151322374949423218798832460689027321228777420707248297672390836809512139200373090784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8889f09526034b4a
  have hBridge24 : q11EdgeS005G029082F03AtanShifted.hi = N3.frac (2346850778575878922802631854582055957465044758484454871524358952586394222132831047797399741819176251529919547978286833539957316765347871894073232985483297531884778862811441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c27aa38b2a22a491
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2346850778575878922802631854582055957465044758484454871524358952586394222132831047797399741819176251529919547978286833539957316765347871894073232985483297531884778862811441783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082F03AtanShifted.hi) = N3.frac (20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2346850778562436371234546850012250310938111966008009865226058499547139060872296401426940151322374949423218798832460689027321228777420707248297672390836809512139200373090784649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082F03AtanShifted.lo) = N3.frac (20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082F03AtanPositive.lo = N3.frac (20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc1716efdd838e39
  have hBridge46 : q11EdgeS005G029082F03AtanPositive.hi = N3.frac (20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b95a1afda3b0314
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082F03AtanShifted.hi) = q11EdgeS005G029082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082F03AtanShifted.lo) = q11EdgeS005G029082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082F03AtanValue_exact : atanI q11EdgeS005G029082F03AtanArgument = q11EdgeS005G029082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082F03AtanArgument q11EdgeS005G029082F03AtanMagnitude q11EdgeS005G029082F03AtanPositive q11EdgeS005G029082F03AtanValue
    q11EdgeS005G029082F03AtanMagnitude_exact q11EdgeS005G029082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F03AtanArgument = N3.frac (2255270551890370087) (362016882750000000) := by simp only [q11EdgeS005G029082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 362016882750000000 ≤ (2255270551890370087 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G029082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F03AtanPositive.lo = N3.frac (20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc1716efdd838e39
  have hBridge10 : q11EdgeS005G029082F03AtanPositive.hi = N3.frac (20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b95a1afda3b0314
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1552107685392 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10532933094512820683553833236766651994564017800081762487612995576581092615228894784328333744069613153465740069355901594231651632778618939041237301137222467272957197164899991552 rfl
  have hInt13 : (20814522199884618007170336773283342499464388055447471686363423374086222932051870604811206205880711099956757278019566260870271898694384223513030538993131646611600140869334570377 : Int) * 1099511627776 < ((1552107685392 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4212054898755350369920579752593268386595846296319222856614490391007942070675961748143356386812422122420428999296692745629367499332321813967481051389121724727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G029082F03AtanPositive.lo) = N3.frac (1552107685392) 1099511627776 := root129_rdn_cert (1552107685392 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1552107685394 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10568186938394043045842137705670970125219429849585883164459132288381296895472682448763892261170931690045422214217297526491969424802689795199097794279577536413317128443444330495 rfl
  have hInt17 : (20814522199898060558812146717819489001258692912870716294567523147607483020033542681019610969807036684725816477819802581762338832025574359858111195248332838396389311121686948471 : Int) * 1099511627776 ≤ (1552107685394 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4176801054874128007632275283688950255940434246815102179768353679207737790432174083707797869711103585840746854435296813369049707308250957809620558246766655586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G029082F03AtanPositive.hi) = N3.frac (1552107685394) 1099511627776 := root129_rup_cert (1552107685394 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G029082F03AtanValue.lo = N3.frac (97006730337) (68719476736) := by simp only [q11EdgeS005G029082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G029082F03AtanValue.hi = N3.frac (776053842697) (549755813888) := by simp only [q11EdgeS005G029082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1552107685392 : Int) * 68719476736 = (97006730337 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G029082F03AtanPositive.lo) = q11EdgeS005G029082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1552107685394 : Int) * 549755813888 = (776053842697 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G029082F03AtanPositive.hi) = q11EdgeS005G029082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G029082F03 : EV := ⟨⟨((1919735187847 : Rat) / 1099511627776), ((959867593929 : Rat) / 549755813888)⟩, ⟨((2792774027575 : Rat) / 2199023255552), ((698193506895 : Rat) / 549755813888)⟩, ⟨((97006730337 : Rat) / 68719476736), ((776053842697 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G029082F03AtU_exact : edge q11EdgeS005G029082F03U q11EdgeS005G029082Y = q11EdgeS005G029082F03 := by
  refine q11Edge082_exact q11EdgeS005G029082F03U q11EdgeS005G029082Y q11EdgeS005G029082F03LogArgument q11EdgeS005G029082F03AtanArgument q11EdgeS005G029082F03LogValue q11EdgeS005G029082F03AtanValue q11EdgeS005G029082F03
    q11EdgeS005G029082F03LogArgument_exact q11EdgeS005G029082F03AtanArgument_exact q11EdgeS005G029082F03LogValue_exact q11EdgeS005G029082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F03U = N3.frac (6765811655671110261) (1924364635402445000) := by simp only [q11EdgeS005G029082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1924364635402445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1924364635402445000 ≤ (6765811655671110261 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G029082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082F03LogValue.lo = N3.frac (2792774027575) (1099511627776) := by simp only [q11EdgeS005G029082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082F03LogValue.hi = N3.frac (698193506895) (274877906944) := by simp only [q11EdgeS005G029082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2792774027575 : Int) * (2199023255552 : Int) = (2792774027575 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.lo) = N3.frac (2792774027575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (698193506895 : Int) * (549755813888 : Int) = (698193506895 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.hi) = N3.frac (698193506895) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082F03AtanValue.lo = N3.frac (97006730337) (68719476736) := by simp only [q11EdgeS005G029082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082F03AtanValue.hi = N3.frac (776053842697) (549755813888) := by simp only [q11EdgeS005G029082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2792774027575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (593750772023 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.lo) - (1 : Rat)) = N3.frac (593750772023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6765811655671110261 : Int) * (593750772023 : Int) * (4231722585411822117600624640000 : Int) = (4017205893916933563646307028003 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.lo) - (1 : Rat))) = N3.frac (4017205893916933563646307028003) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1653016634926493014687744 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (97006730337 : Int) * (1653016634926493014687744 : Int) = (1316927779588897387003125 : Int) * 384872927080489 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082F03AtanValue.lo) = N3.frac (1316927779588897387003125) (1653016634926493014687744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1653016634926493014687744 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4017205893916933563646307028003 : Int) * 1653016634926493014687744 + (1316927779588897387003125 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (7388541009664510874374307028003 : Int) * 4231722585411822117600624640000 * 1653016634926493014687744 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F03AtanValue.lo)) = N3.frac (7388541009664510874374307028003) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((698193506895 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (148437693007 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.hi) - (1 : Rat)) = N3.frac (148437693007) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (6765811655671110261 : Int) * (148437693007 : Int) * (1057930646352955529400156160000 : Int) = (1004301473487690655481165644827 : Int) * 1924364635402445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.hi) - (1 : Rat))) = N3.frac (1004301473487690655481165644827) (1057930646352955529400156160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (776053842697 : Int) * (13224133079411944117501952 : Int) = (10535422236724754729128125 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082F03AtanValue.hi) = N3.frac (10535422236724754729128125) (13224133079411944117501952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1004301473487690655481165644827 : Int) * 13224133079411944117501952 + (10535422236724754729128125 : Int) * 1057930646352955529400156160000) * (1057930646352955529400156160000 : Int) = (1847135252425671033811415644827 : Int) * 1057930646352955529400156160000 * 13224133079411944117501952 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F03AtanValue.hi)) = N3.frac (1847135252425671033811415644827) (1057930646352955529400156160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt79 : (1919735187847 : Int) * 4231722585411822117600624640000 ≤ (7388541009664510874374307028003 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (7388541009664510874374307028003 : Int) * 1099511627776 < ((1919735187847 : Int)+1) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F03AtanValue.lo))) = N3.frac (1919735187847) 1099511627776 := root129_rdn_cert (1919735187847 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1057930646352955529400156160000 : Nat) := by decide +kernel
  have hInt83 : ((1919735187858 : Int)-1) * 1057930646352955529400156160000 < (1847135252425671033811415644827 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1847135252425671033811415644827 : Int) * 1099511627776 ≤ (1919735187858 : Int) * 1057930646352955529400156160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F03AtanValue.hi))) = N3.frac (1919735187858) 1099511627776 := root129_rup_cert (1919735187858 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082F03.g.lo = N3.frac (1919735187847) (1099511627776) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1919735187847 : Int) * 1099511627776 = (1919735187847 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F03AtanValue.lo))) = q11EdgeS005G029082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082F03.g.hi = N3.frac (959867593929) (549755813888) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1919735187858 : Int) * 549755813888 = (959867593929 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F03AtanValue.hi))) = q11EdgeS005G029082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082F03.l.lo = N3.frac (2792774027575) (2199023255552) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2792774027575 : Int) * 2199023255552 = (2792774027575 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.lo) = q11EdgeS005G029082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082F03.l.hi = N3.frac (698193506895) (549755813888) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (698193506895 : Int) * 549755813888 = (698193506895 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F03LogValue.hi) = q11EdgeS005G029082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082F03.a.lo = N3.frac (97006730337) (68719476736) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (97006730337 : Int) * 68719476736 = (97006730337 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082F03AtanValue.lo = q11EdgeS005G029082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082F03.a.hi = N3.frac (776053842697) (549755813888) := by simp only [q11EdgeS005G029082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (776053842697 : Int) * 549755813888 = (776053842697 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082F03AtanValue.hi = q11EdgeS005G029082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082F03_exact : edge (q11EdgeS005G029082X + frequencyEdge 3) q11EdgeS005G029082Y = q11EdgeS005G029082F03 := by
  rw [q11EdgeS005G029082F03U_exact]
  exact q11EdgeS005G029082F03AtU_exact

end Li2Lean.P0.Q11Data
end
