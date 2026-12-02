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

def q11EdgeS005G029082P06U : Rat := ((-1893829203639892239 : Rat) / 1924364635402445000)
def q11EdgeS005G029082P06LogArgument : Rat := ((4766095063123553655454473111532433121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082P06AtanArgument : Rat := ((-631276401213297413 : Rat) / 362016882750000000)
theorem q11EdgeS005G029082P06U_exact : q11EdgeS005G029082X - pinnedEdge 6 = q11EdgeS005G029082P06U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 32 - (32 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (-1893829203639892239 : Int) * 1924364635402445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - pinnedEdge 6) = N3.frac (-1893829203639892239) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082P06U = N3.frac (-1893829203639892239) (1924364635402445000) := by simp only [q11EdgeS005G029082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1893829203639892239 : Int) * 1924364635402445000 = (-1893829203639892239 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - pinnedEdge 6) = q11EdgeS005G029082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082P06LogArgument_exact : q11EdgeS005G029082P06U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082P06LogArgument := by
  have hBridge1 : q11EdgeS005G029082P06U = N3.frac (-1893829203639892239) (1924364635402445000) := by simp only [q11EdgeS005G029082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1893829203639892239 : Int) * (-1893829203639892239 : Int) * (3703179249987585076227111978025000000 : Int) = (3586589052559308427391973111532433121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P06U * q11EdgeS005G029082P06U) = N3.frac (3586589052559308427391973111532433121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06U ^ 2) = (q11EdgeS005G029082P06U * q11EdgeS005G029082P06U) := pow_two q11EdgeS005G029082P06U
  have hBridge8 : (q11EdgeS005G029082P06U ^ 2) = N3.frac (3586589052559308427391973111532433121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3586589052559308427391973111532433121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (4766095063123553655454473111532433121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082P06U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (4766095063123553655454473111532433121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082P06LogArgument = N3.frac (4766095063123553655454473111532433121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4766095063123553655454473111532433121 : Int) * 3703179249987585076227111978025000000 = (4766095063123553655454473111532433121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082P06U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082P06AtanArgument_exact : q11EdgeS005G029082P06U / q11EdgeS005G029082Y = q11EdgeS005G029082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G029082P06U = N3.frac (-1893829203639892239) (1924364635402445000) := by simp only [q11EdgeS005G029082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1893829203639892239 : Int) * 384872927080489 * (362016882750000000 : Int) = (-631276401213297413 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P06U / q11EdgeS005G029082Y) = N3.frac (-631276401213297413) (362016882750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082P06AtanArgument = N3.frac (-631276401213297413) (362016882750000000) := by simp only [q11EdgeS005G029082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-631276401213297413 : Int) * 362016882750000000 = (-631276401213297413 : Int) * 362016882750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P06U / q11EdgeS005G029082Y) = q11EdgeS005G029082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082P06LogK : Int := 0
def q11EdgeS005G029082P06LogDown : Rat := ((1415102156075 : Rat) / 1099511627776)
def q11EdgeS005G029082P06LogUp : Rat := ((353775539019 : Rat) / 274877906944)
def q11EdgeS005G029082P06LogY : Rat := ((315590528299 : Rat) / 2514613783851)
theorem q11EdgeS005G029082P06LogK_exact : logRed q11EdgeS005G029082P06LogArgument = q11EdgeS005G029082P06LogK := by
  have hBridge1 : q11EdgeS005G029082P06LogArgument = N3.frac (4766095063123553655454473111532433121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1353582551852948477369373577007666719 : Int) * 4766095063123553655454473111532433121 + (1742098527350018860860239286779441245 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082P06LogArgument.num = (4766095063123553655454473111532433121 : Int) ∧ q11EdgeS005G029082P06LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (-1353582551852948477369373577007666719) (1742098527350018860860239286779441245) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 4766095063123553655454473111532433121 := by decide +kernel
  have hInt6 : (4766095063123553655454473111532433121 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4766095063123553655454473111532433121 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4766095063123553655454473111532433121 : Int) * 1 * (3703179249987585076227111978025000000 : Int) = (4766095063123553655454473111532433121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P06LogArgument / pow2z (0 : Int)) = N3.frac (4766095063123553655454473111532433121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (4766095063123553655454473111532433121 : Int) * 3 ≤ (4 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3703179249987585076227111978025000000 ≤ (4766095063123553655454473111532433121 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 121 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4766095063123553655454473111532433121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G029082P06LogDown_exact : rdn (q11EdgeS005G029082P06LogArgument / pow2z q11EdgeS005G029082P06LogK) = q11EdgeS005G029082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P06LogArgument = N3.frac (4766095063123553655454473111532433121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4766095063123553655454473111532433121 : Int) * 1 * (3703179249987585076227111978025000000 : Int) = (4766095063123553655454473111532433121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P06LogArgument / pow2z q11EdgeS005G029082P06LogK) = N3.frac (4766095063123553655454473111532433121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3703179249987585076227111978025000000 : Nat) := by decide +kernel
  have hInt17 : (1415102156075 : Int) * 3703179249987585076227111978025000000 ≤ (4766095063123553655454473111532433121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4766095063123553655454473111532433121 : Int) * 1099511627776 < ((1415102156075 : Int)+1) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082P06LogArgument / pow2z q11EdgeS005G029082P06LogK)) = N3.frac (1415102156075) 1099511627776 := root129_rdn_cert (1415102156075 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P06LogDown = N3.frac (1415102156075) (1099511627776) := by simp only [q11EdgeS005G029082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1415102156075 : Int) * 1099511627776 = (1415102156075 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082P06LogArgument / pow2z q11EdgeS005G029082P06LogK)) = q11EdgeS005G029082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P06LogUp_exact : rup (q11EdgeS005G029082P06LogArgument / pow2z q11EdgeS005G029082P06LogK) = q11EdgeS005G029082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P06LogArgument = N3.frac (4766095063123553655454473111532433121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4766095063123553655454473111532433121 : Int) * 1 * (3703179249987585076227111978025000000 : Int) = (4766095063123553655454473111532433121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P06LogArgument / pow2z q11EdgeS005G029082P06LogK) = N3.frac (4766095063123553655454473111532433121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3703179249987585076227111978025000000 : Nat) := by decide +kernel
  have hInt17 : ((1415102156076 : Int)-1) * 3703179249987585076227111978025000000 < (4766095063123553655454473111532433121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4766095063123553655454473111532433121 : Int) * 1099511627776 ≤ (1415102156076 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082P06LogArgument / pow2z q11EdgeS005G029082P06LogK)) = N3.frac (1415102156076) 1099511627776 := root129_rup_cert (1415102156076 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P06LogUp = N3.frac (353775539019) (274877906944) := by simp only [q11EdgeS005G029082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1415102156076 : Int) * 274877906944 = (353775539019 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082P06LogArgument / pow2z q11EdgeS005G029082P06LogK)) = q11EdgeS005G029082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P06LogY_exact : logCoordinate q11EdgeS005G029082P06LogDown = q11EdgeS005G029082P06LogY := by
  have hBridge1 : q11EdgeS005G029082P06LogDown = N3.frac (1415102156075) (1099511627776) := by simp only [q11EdgeS005G029082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1415102156075 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (315590528299 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082P06LogDown - (1 : Rat)) = N3.frac (315590528299) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1415102156075 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2514613783851 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P06LogDown + (1 : Rat)) = N3.frac (2514613783851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (315590528299 : Int) * 1099511627776 * (2514613783851 : Int) = (315590528299 : Int) * 1099511627776 * (2514613783851 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082P06LogDown - (1 : Rat)) / (q11EdgeS005G029082P06LogDown + (1 : Rat))) = N3.frac (315590528299) (2514613783851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082P06LogDown = ((q11EdgeS005G029082P06LogDown - (1 : Rat)) / (q11EdgeS005G029082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082P06LogDown = N3.frac (315590528299) (2514613783851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (315590528299 : Int) * 2514613783851 = (315590528299 : Int) * 2514613783851 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082P06LogDown = q11EdgeS005G029082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082P06LogH0 : Rat := ((3912636830810742026781951173759787739323043400164073809406510949663514229039875896788892692525044000483808089285300733984698412 : Rat) / 3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385)
def q11EdgeS005G029082P06LogH1 : Rat := ((207129121237646009807047238043357665605050687365032637294038803756647694395247681965009718082011981227 : Rat) / 615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385)
def q11EdgeS005G029082P06LogH2 : Rat := ((19689615581079691351412242539953174497412631072081072254949055441148641569632 : Rat) / 97339358632893525928468772046665066068394040439306632492395910773882196881385)
def q11EdgeS005G029082P06LogH3 : Rat := ((445280490401486926228537042900050044647726679787271 : Rat) / 3078760403667130672048079836865250537142379367170877)
def q11EdgeS005G029082P06LogH4 : Rat := ((7828053748359584278976980 : Rat) / 69556107301267881232292211)
def q11EdgeS005G029082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P06LogP1 : Rat := ((99597381552041919833401 : Rat) / 6323282481933443748390201)
def q11EdgeS005G029082P06LogP2 : Rat := ((9919638412023020139987673098909136367595226801 : Rat) / 39983901346326372364260777102146110871978952820401)
def q11EdgeS005G029082P06LogP3 : Rat := ((987970011780547950679362895408344640736681052784539757354500730180201 : Rat) / 252829502942580586827191615705623548229594910231965279201028339672421290601)
def q11EdgeS005G029082P06LogP4 : Rat := ((98399226225282584673743208483721340885509923971515731127592108541996842348158638878628693601 : Rat) / 1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801)
def q11EdgeS005G029082P06LogP5 : Rat := ((9800305278785159173941700927465547760257882254303992358712852545199777294393110397662866286895008885047092194767001 : Rat) / 10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001)
def q11EdgeS005G029082P06LogP6 : Rat := ((976084744177656056446690337808901339496449243744681840260513924225462965064589100042530204357111925502976127052369685200609672125932400401 : Rat) / 63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201)
theorem q11EdgeS005G029082P06LogH6_exact : hsum (q11EdgeS005G029082P06LogY ^ 2) 6 0 = q11EdgeS005G029082P06LogH6 := by
  have hBridge1 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge8 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082P06LogH5_exact : hsum (q11EdgeS005G029082P06LogY ^ 2) 5 1 = q11EdgeS005G029082P06LogH5 := by
  have hBridge1 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge8 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99597381552041919833401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6323282481933443748390201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH6)) = q11EdgeS005G029082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 5 0 q11EdgeS005G029082P06LogH6 q11EdgeS005G029082P06LogH5 q11EdgeS005G029082P06LogH6_exact hBridge32
theorem q11EdgeS005G029082P06LogH4_exact : hsum (q11EdgeS005G029082P06LogY ^ 2) 4 2 = q11EdgeS005G029082P06LogH4 := by
  have hBridge1 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge8 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P06LogH4 = N3.frac (7828053748359584278976980) (69556107301267881232292211) := by simp only [q11EdgeS005G029082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69556107301267881232292211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99597381552041919833401 : Int) * (1 : Int) * (69556107301267881232292211 : Int) = (99597381552041919833401 : Int) * 6323282481933443748390201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH5) = N3.frac (99597381552041919833401) (69556107301267881232292211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69556107301267881232292211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (69556107301267881232292211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69556107301267881232292211 + (99597381552041919833401 : Int) * 9) * (69556107301267881232292211 : Int) = (7828053748359584278976980 : Int) * 9 * 69556107301267881232292211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH5)) = N3.frac (7828053748359584278976980) (69556107301267881232292211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69556107301267881232292211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (69556107301267881232292211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7828053748359584278976980 : Int) * 69556107301267881232292211 = (7828053748359584278976980 : Int) * 69556107301267881232292211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH5)) = q11EdgeS005G029082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 4 1 q11EdgeS005G029082P06LogH5 q11EdgeS005G029082P06LogH4 q11EdgeS005G029082P06LogH5_exact hBridge32
theorem q11EdgeS005G029082P06LogH3_exact : hsum (q11EdgeS005G029082P06LogY ^ 2) 3 3 = q11EdgeS005G029082P06LogH3 := by
  have hBridge1 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge8 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P06LogH3 = N3.frac (445280490401486926228537042900050044647726679787271) (3078760403667130672048079836865250537142379367170877) := by simp only [q11EdgeS005G029082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P06LogH4 = N3.frac (7828053748359584278976980) (69556107301267881232292211) := by simp only [q11EdgeS005G029082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (69556107301267881232292211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (439822914809590096006868548123607219591768481024411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99597381552041919833401 : Int) * (7828053748359584278976980 : Int) * (439822914809590096006868548123607219591768481024411 : Int) = (779653655985261460238356396634689293708314108980 : Int) * 6323282481933443748390201 * 69556107301267881232292211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH4) = N3.frac (779653655985261460238356396634689293708314108980) (439822914809590096006868548123607219591768481024411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (439822914809590096006868548123607219591768481024411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3078760403667130672048079836865250537142379367170877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 439822914809590096006868548123607219591768481024411 + (779653655985261460238356396634689293708314108980 : Int) * 7) * (3078760403667130672048079836865250537142379367170877 : Int) = (445280490401486926228537042900050044647726679787271 : Int) * 7 * 439822914809590096006868548123607219591768481024411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH4)) = N3.frac (445280490401486926228537042900050044647726679787271) (3078760403667130672048079836865250537142379367170877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3078760403667130672048079836865250537142379367170877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3078760403667130672048079836865250537142379367170877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (445280490401486926228537042900050044647726679787271 : Int) * 3078760403667130672048079836865250537142379367170877 = (445280490401486926228537042900050044647726679787271 : Int) * 3078760403667130672048079836865250537142379367170877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH4)) = q11EdgeS005G029082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 3 2 q11EdgeS005G029082P06LogH4 q11EdgeS005G029082P06LogH3 q11EdgeS005G029082P06LogH4_exact hBridge32
theorem q11EdgeS005G029082P06LogH2_exact : hsum (q11EdgeS005G029082P06LogY ^ 2) 2 4 = q11EdgeS005G029082P06LogH2 := by
  have hBridge1 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge8 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P06LogH2 = N3.frac (19689615581079691351412242539953174497412631072081072254949055441148641569632) (97339358632893525928468772046665066068394040439306632492395910773882196881385) := by simp only [q11EdgeS005G029082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P06LogH3 = N3.frac (445280490401486926228537042900050044647726679787271) (3078760403667130672048079836865250537142379367170877) := by simp only [q11EdgeS005G029082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3078760403667130672048079836865250537142379367170877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19467871726578705185693754409333013213678808087861326498479182154776439376277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99597381552041919833401 : Int) * (445280490401486926228537042900050044647726679787271 : Int) * (19467871726578705185693754409333013213678808087861326498479182154776439376277 : Int) = (44348770900197233143697626124032256746764596843949151293974657274440438671 : Int) * 6323282481933443748390201 * 3078760403667130672048079836865250537142379367170877 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH3) = N3.frac (44348770900197233143697626124032256746764596843949151293974657274440438671) (19467871726578705185693754409333013213678808087861326498479182154776439376277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19467871726578705185693754409333013213678808087861326498479182154776439376277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (97339358632893525928468772046665066068394040439306632492395910773882196881385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19467871726578705185693754409333013213678808087861326498479182154776439376277 + (44348770900197233143697626124032256746764596843949151293974657274440438671 : Int) * 5) * (97339358632893525928468772046665066068394040439306632492395910773882196881385 : Int) = (19689615581079691351412242539953174497412631072081072254949055441148641569632 : Int) * 5 * 19467871726578705185693754409333013213678808087861326498479182154776439376277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH3)) = N3.frac (19689615581079691351412242539953174497412631072081072254949055441148641569632) (97339358632893525928468772046665066068394040439306632492395910773882196881385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97339358632893525928468772046665066068394040439306632492395910773882196881385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97339358632893525928468772046665066068394040439306632492395910773882196881385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19689615581079691351412242539953174497412631072081072254949055441148641569632 : Int) * 97339358632893525928468772046665066068394040439306632492395910773882196881385 = (19689615581079691351412242539953174497412631072081072254949055441148641569632 : Int) * 97339358632893525928468772046665066068394040439306632492395910773882196881385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH3)) = q11EdgeS005G029082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 2 3 q11EdgeS005G029082P06LogH3 q11EdgeS005G029082P06LogH2 q11EdgeS005G029082P06LogH3_exact hBridge32
theorem q11EdgeS005G029082P06LogH1_exact : hsum (q11EdgeS005G029082P06LogY ^ 2) 1 5 = q11EdgeS005G029082P06LogH1 := by
  have hBridge1 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge8 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P06LogH1 = N3.frac (207129121237646009807047238043357665605050687365032637294038803756647694395247681965009718082011981227) (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385) := by simp only [q11EdgeS005G029082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P06LogH2 = N3.frac (19689615581079691351412242539953174497412631072081072254949055441148641569632) (97339358632893525928468772046665066068394040439306632492395910773882196881385) := by simp only [q11EdgeS005G029082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97339358632893525928468772046665066068394040439306632492395910773882196881385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99597381552041919833401 : Int) * (19689615581079691351412242539953174497412631072081072254949055441148641569632 : Int) * (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 : Int) = (1961034155641823597049888228764837626385788295831541987453536809665375843358961743843540436580878432 : Int) * 6323282481933443748390201 * 97339358632893525928468772046665066068394040439306632492395910773882196881385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH2) = N3.frac (1961034155641823597049888228764837626385788295831541987453536809665375843358961743843540436580878432) (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 + (1961034155641823597049888228764837626385788295831541987453536809665375843358961743843540436580878432 : Int) * 3) * (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 : Int) = (207129121237646009807047238043357665605050687365032637294038803756647694395247681965009718082011981227 : Int) * 3 * 615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH2)) = N3.frac (207129121237646009807047238043357665605050687365032637294038803756647694395247681965009718082011981227) (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (207129121237646009807047238043357665605050687365032637294038803756647694395247681965009718082011981227 : Int) * 615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 = (207129121237646009807047238043357665605050687365032637294038803756647694395247681965009718082011981227 : Int) * 615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH2)) = q11EdgeS005G029082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 1 4 q11EdgeS005G029082P06LogH2 q11EdgeS005G029082P06LogH1 q11EdgeS005G029082P06LogH2_exact hBridge32
theorem q11EdgeS005G029082P06LogH0_exact : hsum (q11EdgeS005G029082P06LogY ^ 2) 0 6 = q11EdgeS005G029082P06LogH0 := by
  have hBridge1 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge8 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P06LogH0 = N3.frac (3912636830810742026781951173759787739323043400164073809406510949663514229039875896788892692525044000483808089285300733984698412) (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385) := by simp only [q11EdgeS005G029082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P06LogH1 = N3.frac (207129121237646009807047238043357665605050687365032637294038803756647694395247681965009718082011981227) (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385) := by simp only [q11EdgeS005G029082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (99597381552041919833401 : Int) * (207129121237646009807047238043357665605050687365032637294038803756647694395247681965009718082011981227 : Int) * (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 : Int) = (20629518118444978923317595317552587172844774990351841072185710256672785141228483280507921549476205561794324043811921779563027 : Int) * 6323282481933443748390201 * 615504261246012558629992049443778483935994697207603285919755800840946955655666160663498532936293308385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH1) = N3.frac (20629518118444978923317595317552587172844774990351841072185710256672785141228483280507921549476205561794324043811921779563027) (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 + (20629518118444978923317595317552587172844774990351841072185710256672785141228483280507921549476205561794324043811921779563027 : Int) * 1) * (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 : Int) = (3912636830810742026781951173759787739323043400164073809406510949663514229039875896788892692525044000483808089285300733984698412 : Int) * 1 * 3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH1)) = N3.frac (3912636830810742026781951173759787739323043400164073809406510949663514229039875896788892692525044000483808089285300733984698412) (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3912636830810742026781951173759787739323043400164073809406510949663514229039875896788892692525044000483808089285300733984698412 : Int) * 3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 = (3912636830810742026781951173759787739323043400164073809406510949663514229039875896788892692525044000483808089285300733984698412 : Int) * 3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P06LogY ^ 2) * q11EdgeS005G029082P06LogH1)) = q11EdgeS005G029082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 0 5 q11EdgeS005G029082P06LogH1 q11EdgeS005G029082P06LogH0 q11EdgeS005G029082P06LogH1_exact hBridge32
theorem q11EdgeS005G029082P06LogP0_exact : (q11EdgeS005G029082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P06LogP0 := by
  have hBridge1 : q11EdgeS005G029082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082P06LogP1_exact : (q11EdgeS005G029082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P06LogP1 := by
  have hBridge1 : q11EdgeS005G029082P06LogP1 = N3.frac (99597381552041919833401) (6323282481933443748390201) := by simp only [q11EdgeS005G029082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge10 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (99597381552041919833401 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 1 * 6323282481933443748390201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P06LogP0 * (q11EdgeS005G029082P06LogY ^ 2)) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (99597381552041919833401 : Int) * 6323282481933443748390201 = (99597381552041919833401 : Int) * 6323282481933443748390201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P06LogP0 * (q11EdgeS005G029082P06LogY ^ 2)) = q11EdgeS005G029082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 0 q11EdgeS005G029082P06LogP0 q11EdgeS005G029082P06LogP1 q11EdgeS005G029082P06LogP0_exact hBridge19
theorem q11EdgeS005G029082P06LogP2_exact : (q11EdgeS005G029082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P06LogP2 := by
  have hBridge1 : q11EdgeS005G029082P06LogP2 = N3.frac (9919638412023020139987673098909136367595226801) (39983901346326372364260777102146110871978952820401) := by simp only [q11EdgeS005G029082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P06LogP1 = N3.frac (99597381552041919833401) (6323282481933443748390201) := by simp only [q11EdgeS005G029082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge10 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge9.trans hBridge8
  have hInt11 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39983901346326372364260777102146110871978952820401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99597381552041919833401 : Int) * (99597381552041919833401 : Int) * (39983901346326372364260777102146110871978952820401 : Int) = (9919638412023020139987673098909136367595226801 : Int) * 6323282481933443748390201 * 6323282481933443748390201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P06LogP1 * (q11EdgeS005G029082P06LogY ^ 2)) = N3.frac (9919638412023020139987673098909136367595226801) (39983901346326372364260777102146110871978952820401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39983901346326372364260777102146110871978952820401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39983901346326372364260777102146110871978952820401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9919638412023020139987673098909136367595226801 : Int) * 39983901346326372364260777102146110871978952820401 = (9919638412023020139987673098909136367595226801 : Int) * 39983901346326372364260777102146110871978952820401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P06LogP1 * (q11EdgeS005G029082P06LogY ^ 2)) = q11EdgeS005G029082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 1 q11EdgeS005G029082P06LogP1 q11EdgeS005G029082P06LogP2 q11EdgeS005G029082P06LogP1_exact hBridge19
theorem q11EdgeS005G029082P06LogP3_exact : (q11EdgeS005G029082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P06LogP3 := by
  have hBridge1 : q11EdgeS005G029082P06LogP3 = N3.frac (987970011780547950679362895408344640736681052784539757354500730180201) (252829502942580586827191615705623548229594910231965279201028339672421290601) := by simp only [q11EdgeS005G029082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P06LogP2 = N3.frac (9919638412023020139987673098909136367595226801) (39983901346326372364260777102146110871978952820401) := by simp only [q11EdgeS005G029082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge10 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge9.trans hBridge8
  have hInt11 : (39983901346326372364260777102146110871978952820401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (252829502942580586827191615705623548229594910231965279201028339672421290601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9919638412023020139987673098909136367595226801 : Int) * (99597381552041919833401 : Int) * (252829502942580586827191615705623548229594910231965279201028339672421290601 : Int) = (987970011780547950679362895408344640736681052784539757354500730180201 : Int) * 39983901346326372364260777102146110871978952820401 * 6323282481933443748390201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P06LogP2 * (q11EdgeS005G029082P06LogY ^ 2)) = N3.frac (987970011780547950679362895408344640736681052784539757354500730180201) (252829502942580586827191615705623548229594910231965279201028339672421290601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252829502942580586827191615705623548229594910231965279201028339672421290601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (252829502942580586827191615705623548229594910231965279201028339672421290601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (987970011780547950679362895408344640736681052784539757354500730180201 : Int) * 252829502942580586827191615705623548229594910231965279201028339672421290601 = (987970011780547950679362895408344640736681052784539757354500730180201 : Int) * 252829502942580586827191615705623548229594910231965279201028339672421290601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P06LogP2 * (q11EdgeS005G029082P06LogY ^ 2)) = q11EdgeS005G029082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 2 q11EdgeS005G029082P06LogP2 q11EdgeS005G029082P06LogP3 q11EdgeS005G029082P06LogP2_exact hBridge19
theorem q11EdgeS005G029082P06LogP4_exact : (q11EdgeS005G029082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P06LogP4 := by
  have hBridge1 : q11EdgeS005G029082P06LogP4 = N3.frac (98399226225282584673743208483721340885509923971515731127592108541996842348158638878628693601) (1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801) := by simp only [q11EdgeS005G029082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P06LogP3 = N3.frac (987970011780547950679362895408344640736681052784539757354500730180201) (252829502942580586827191615705623548229594910231965279201028339672421290601) := by simp only [q11EdgeS005G029082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge10 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge9.trans hBridge8
  have hInt11 : (252829502942580586827191615705623548229594910231965279201028339672421290601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (987970011780547950679362895408344640736681052784539757354500730180201 : Int) * (99597381552041919833401 : Int) * (1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801 : Int) = (98399226225282584673743208483721340885509923971515731127592108541996842348158638878628693601 : Int) * 252829502942580586827191615705623548229594910231965279201028339672421290601 * 6323282481933443748390201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P06LogP3 * (q11EdgeS005G029082P06LogY ^ 2)) = N3.frac (98399226225282584673743208483721340885509923971515731127592108541996842348158638878628693601) (1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98399226225282584673743208483721340885509923971515731127592108541996842348158638878628693601 : Int) * 1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801 = (98399226225282584673743208483721340885509923971515731127592108541996842348158638878628693601 : Int) * 1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P06LogP3 * (q11EdgeS005G029082P06LogY ^ 2)) = q11EdgeS005G029082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 3 q11EdgeS005G029082P06LogP3 q11EdgeS005G029082P06LogP4 q11EdgeS005G029082P06LogP3_exact hBridge19
theorem q11EdgeS005G029082P06LogP5_exact : (q11EdgeS005G029082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P06LogP5 := by
  have hBridge1 : q11EdgeS005G029082P06LogP5 = N3.frac (9800305278785159173941700927465547760257882254303992358712852545199777294393110397662866286895008885047092194767001) (10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001) := by simp only [q11EdgeS005G029082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P06LogP4 = N3.frac (98399226225282584673743208483721340885509923971515731127592108541996842348158638878628693601) (1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801) := by simp only [q11EdgeS005G029082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge10 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge9.trans hBridge8
  have hInt11 : (1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (98399226225282584673743208483721340885509923971515731127592108541996842348158638878628693601 : Int) * (99597381552041919833401 : Int) * (10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001 : Int) = (9800305278785159173941700927465547760257882254303992358712852545199777294393110397662866286895008885047092194767001 : Int) * 1598712366872759892545433894659164893340245966772995547843521560625836248456275741983113072561800801 * 6323282481933443748390201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P06LogP4 * (q11EdgeS005G029082P06LogY ^ 2)) = N3.frac (9800305278785159173941700927465547760257882254303992358712852545199777294393110397662866286895008885047092194767001) (10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9800305278785159173941700927465547760257882254303992358712852545199777294393110397662866286895008885047092194767001 : Int) * 10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001 = (9800305278785159173941700927465547760257882254303992358712852545199777294393110397662866286895008885047092194767001 : Int) * 10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P06LogP4 * (q11EdgeS005G029082P06LogY ^ 2)) = q11EdgeS005G029082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 4 q11EdgeS005G029082P06LogP4 q11EdgeS005G029082P06LogP5 q11EdgeS005G029082P06LogP4_exact hBridge19
theorem q11EdgeS005G029082P06LogP6_exact : (q11EdgeS005G029082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P06LogP6 := by
  have hBridge1 : q11EdgeS005G029082P06LogP6 = N3.frac (976084744177656056446690337808901339496449243744681840260513924225462965064589100042530204357111925502976127052369685200609672125932400401) (63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201) := by simp only [q11EdgeS005G029082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P06LogP5 = N3.frac (9800305278785159173941700927465547760257882254303992358712852545199777294393110397662866286895008885047092194767001) (10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001) := by simp only [q11EdgeS005G029082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge10 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge9.trans hBridge8
  have hInt11 : (10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9800305278785159173941700927465547760257882254303992358712852545199777294393110397662866286895008885047092194767001 : Int) * (99597381552041919833401 : Int) * (63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201 : Int) = (976084744177656056446690337808901339496449243744681840260513924225462965064589100042530204357111925502976127052369685200609672125932400401 : Int) * 10109109903096875448983463840109701693896619805646031086582662959498289464671811463658142262274202064732503286341529382351001 * 6323282481933443748390201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P06LogP5 * (q11EdgeS005G029082P06LogY ^ 2)) = N3.frac (976084744177656056446690337808901339496449243744681840260513924225462965064589100042530204357111925502976127052369685200609672125932400401) (63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (976084744177656056446690337808901339496449243744681840260513924225462965064589100042530204357111925502976127052369685200609672125932400401 : Int) * 63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201 = (976084744177656056446690337808901339496449243744681840260513924225462965064589100042530204357111925502976127052369685200609672125932400401 : Int) * 63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P06LogP5 * (q11EdgeS005G029082P06LogY ^ 2)) = q11EdgeS005G029082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06LogY ^ 2) 5 q11EdgeS005G029082P06LogP5 q11EdgeS005G029082P06LogP6 q11EdgeS005G029082P06LogP5_exact hBridge19
def q11EdgeS005G029082P06LogPositive : QI := ⟨((277445945127 : Rat) / 1099511627776), ((277445945137 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P06LogPositive_exact : logPos q11EdgeS005G029082P06LogArgument q11EdgeS005G029082P06LogK = q11EdgeS005G029082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082P06LogArgument q11EdgeS005G029082P06LogK q11EdgeS005G029082P06LogDown q11EdgeS005G029082P06LogUp q11EdgeS005G029082P06LogY q11EdgeS005G029082P06LogH0 q11EdgeS005G029082P06LogP6 q11EdgeS005G029082P06LogPositive
    q11EdgeS005G029082P06LogDown_exact q11EdgeS005G029082P06LogUp_exact q11EdgeS005G029082P06LogY_exact q11EdgeS005G029082P06LogH0_exact q11EdgeS005G029082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P06LogDown = N3.frac (1415102156075) (1099511627776) := by simp only [q11EdgeS005G029082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P06LogUp = N3.frac (353775539019) (274877906944) := by simp only [q11EdgeS005G029082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P06LogY = N3.frac (315590528299) (2514613783851) := by simp only [q11EdgeS005G029082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082P06LogH0 = N3.frac (3912636830810742026781951173759787739323043400164073809406510949663514229039875896788892692525044000483808089285300733984698412) (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385) := by simp only [q11EdgeS005G029082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P06LogP6 = N3.frac (976084744177656056446690337808901339496449243744681840260513924225462965064589100042530204357111925502976127052369685200609672125932400401) (63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201) := by simp only [q11EdgeS005G029082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1415102156075 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2514613783851 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2514613783851 ≤ (315590528299 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G029082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (315590528299 : Int) * (3912636830810742026781951173759787739323043400164073809406510949663514229039875896788892692525044000483808089285300733984698412 : Int) * (9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 : Int) = (1234791124477687156716317977804874558775062163282285316790630226254636651827598121805003042509199204400905406492877819973323435225266361188 : Int) * 2514613783851 * 3892007312692297047858633578442235152150198625173721968334325239406841443898647413508384770975567794922013765241488812205135385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0) = N3.frac (1234791124477687156716317977804874558775062163282285316790630226254636651827598121805003042509199204400905406492877819973323435225266361188) (9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1234791124477687156716317977804874558775062163282285316790630226254636651827598121805003042509199204400905406492877819973323435225266361188 : Int) * (9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 : Int) = (2469582248955374313432635955609749117550124326564570633581260452509273303655196243610006085018398408801810812985755639946646870450532722376 : Int) * 1 * 9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) = N3.frac (2469582248955374313432635955609749117550124326564570633581260452509273303655196243610006085018398408801810812985755639946646870450532722376) (9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (160741047257596213818428616620656742403686720933800950532088508329761878078782005128200129215234978562615396565387101583748609769605221552087965062291508964345051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (315590528299 : Int) * (976084744177656056446690337808901339496449243744681840260513924225462965064589100042530204357111925502976127052369685200609672125932400401 : Int) * (160741047257596213818428616620656742403686720933800950532088508329761878078782005128200129215234978562615396565387101583748609769605221552087965062291508964345051 : Int) = (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899 : Int) * 2514613783851 * 63922757558192365613231395178349273013155789896346628483542964613690266722176631029635860470034996743122366929693221731052477125661075531514490941201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) = N3.frac (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899) (160741047257596213818428616620656742403686720933800950532088508329761878078782005128200129215234978562615396565387101583748609769605221552087965062291508964345051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2514613783851 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (315590528299 : Int) * (315590528299 : Int) * (6323282481933443748390201 : Int) = (99597381552041919833401 : Int) * 2514613783851 * 2514613783851 := by decide +kernel
  have hBridge36 : (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) = N3.frac (99597381552041919833401) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G029082P06LogY ^ 2) = (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogY) := pow_two q11EdgeS005G029082P06LogY
  have hBridge38 : (q11EdgeS005G029082P06LogY ^ 2) = N3.frac (99597381552041919833401) (6323282481933443748390201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6323282481933443748390201 - (99597381552041919833401 : Int) * 1) * (6323282481933443748390201 : Int) = (6223685100381401828556800 : Int) * 1 * 6323282481933443748390201 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2)) = N3.frac (6223685100381401828556800) (6323282481933443748390201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (160741047257596213818428616620656742403686720933800950532088508329761878078782005128200129215234978562615396565387101583748609769605221552087965062291508964345051 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6323282481933443748390201 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (158209231312233847551927288861896130992373641048760070812330707031006476707237363726814441955999293557952051442630488135724674008697219828117566160196051193036800 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6223685100381401828556800 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899 : Int) * 6323282481933443748390201 * (158209231312233847551927288861896130992373641048760070812330707031006476707237363726814441955999293557952051442630488135724674008697219828117566160196051193036800 : Int) = (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899 : Int) * 160741047257596213818428616620656742403686720933800950532088508329761878078782005128200129215234978562615396565387101583748609769605221552087965062291508964345051 * (6223685100381401828556800 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))) = N3.frac (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899) (158209231312233847551927288861896130992373641048760070812330707031006476707237363726814441955999293557952051442630488135724674008697219828117566160196051193036800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (158209231312233847551927288861896130992373641048760070812330707031006476707237363726814441955999293557952051442630488135724674008697219828117566160196051193036800 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (79104615656116923775963644430948065496186820524380035406165353515503238353618681863407220977999646778976025721315244067862337004348609914058783080098025596518400 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899 : Int) * (79104615656116923775963644430948065496186820524380035406165353515503238353618681863407220977999646778976025721315244067862337004348609914058783080098025596518400 : Int) = (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899 : Int) * 1 * 158209231312233847551927288861896130992373641048760070812330707031006476707237363726814441955999293557952051442630488135724674008697219828117566160196051193036800 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2)))) = N3.frac (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899) (79104615656116923775963644430948065496186820524380035406165353515503238353618681863407220977999646778976025721315244067862337004348609914058783080098025596518400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G029082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G029082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G029082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G029082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((353775539019 : Int) * 1099511627776 - (1415102156075 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G029082P06LogUp - q11EdgeS005G029082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1415102156075 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1415102156075 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1415102156075 : Int) = (1 : Int) * 1099511627776 * (1415102156075 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G029082P06LogUp - q11EdgeS005G029082P06LogDown) / q11EdgeS005G029082P06LogDown) = N3.frac (1) (1415102156075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (79104615656116923775963644430948065496186820524380035406165353515503238353618681863407220977999646778976025721315244067862337004348609914058783080098025596518400 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2469582248955374313432635955609749117550124326564570633581260452509273303655196243610006085018398408801810812985755639946646870450532722376 : Int) * 79104615656116923775963644430948065496186820524380035406165353515503238353618681863407220977999646778976025721315244067862337004348609914058783080098025596518400 - (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899 : Int) * 9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635) * (2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600 : Int) = (512330074891758789263170417709366839599469109423063203550592596889166021450047647332477434752517080891673407294360496120369865181865322325491891993849489175735819 : Int) * 9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 * 79104615656116923775963644430948065496186820524380035406165353515503238353618681863407220977999646778976025721315244067862337004348609914058783080098025596518400 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))))) = N3.frac (512330074891758789263170417709366839599469109423063203550592596889166021450047647332477434752517080891673407294360496120369865181865322325491891993849489175735819) (2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G029082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((512330074891758789263170417709366839599469109423063203550592596889166021450047647332477434752517080891673407294360496120369865181865322325491891993849489175735819 : Int) * 1 + (0 : Int) * 2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600) * (2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600 : Int) = (512330074891758789263170417709366839599469109423063203550592596889166021450047647332477434752517080891673407294360496120369865181865322325491891993849489175735819 : Int) * 2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))))) + ((q11EdgeS005G029082P06LogK : Rat) * L2.lo)) = N3.frac (512330074891758789263170417709366839599469109423063203550592596889166021450047647332477434752517080891673407294360496120369865181865322325491891993849489175735819) (2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (79104615656116923775963644430948065496186820524380035406165353515503238353618681863407220977999646778976025721315244067862337004348609914058783080098025596518400 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2469582248955374313432635955609749117550124326564570633581260452509273303655196243610006085018398408801810812985755639946646870450532722376 : Int) * 79104615656116923775963644430948065496186820524380035406165353515503238353618681863407220977999646778976025721315244067862337004348609914058783080098025596518400 + (308043100079620739165527968439169947836453171468023163039487117135559511532592654739779070561725384227357367233242294592312728223112180700512789447899 : Int) * 9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635) * (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 : Int) = (1536990224722715005201772846959591825938039500236003399057853357775579080389019106773451573087477219541525931054094522915028908912812127122834951809427437102183903 : Int) * 9786895235344939217576675419625153358178333663529311061006221194069729018058382109823233680058096573462021417670607804831839041688581667635 * 79104615656116923775963644430948065496186820524380035406165353515503238353618681863407220977999646778976025721315244067862337004348609914058783080098025596518400 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))))) = N3.frac (1536990224722715005201772846959591825938039500236003399057853357775579080389019106773451573087477219541525931054094522915028908912812127122834951809427437102183903) (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1415102156075 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1536990224722715005201772846959591825938039500236003399057853357775579080389019106773451573087477219541525931054094522915028908912812127122834951809427437102183903 : Int) * 1415102156075 + (1 : Int) * 6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800) * (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 : Int) = (1536990224727019327246207764050776430026328484325845116021246305891488997151240834033728610612506315886799812875588696968092262975884905307906407950649065688675807 : Int) * 6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 * 1415102156075 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))))) + ((q11EdgeS005G029082P06LogUp - q11EdgeS005G029082P06LogDown) / q11EdgeS005G029082P06LogDown)) = N3.frac (1536990224727019327246207764050776430026328484325845116021246305891488997151240834033728610612506315886799812875588696968092262975884905307906407950649065688675807) (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G029082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1536990224727019327246207764050776430026328484325845116021246305891488997151240834033728610612506315886799812875588696968092262975884905307906407950649065688675807 : Int) * 1 + (0 : Int) * 6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800) * (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 : Int) = (1536990224727019327246207764050776430026328484325845116021246305891488997151240834033728610612506315886799812875588696968092262975884905307906407950649065688675807 : Int) * 6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))))) + ((q11EdgeS005G029082P06LogUp - q11EdgeS005G029082P06LogDown) / q11EdgeS005G029082P06LogDown)) + ((q11EdgeS005G029082P06LogK : Rat) * L2.hi)) = N3.frac (1536990224727019327246207764050776430026328484325845116021246305891488997151240834033728610612506315886799812875588696968092262975884905307906407950649065688675807) (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600 : Nat) := by decide +kernel
  have hInt113 : (277445945127 : Int) * 2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600 ≤ (512330074891758789263170417709366839599469109423063203550592596889166021450047647332477434752517080891673407294360496120369865181865322325491891993849489175735819 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (512330074891758789263170417709366839599469109423063203550592596889166021450047647332477434752517080891673407294360496120369865181865322325491891993849489175735819 : Int) * 1099511627776 < ((277445945127 : Int)+1) * 2030351801840334376916400207061000347735461726792420908758244073564583117742879501160785338435324267327051326847091264408466649778280987794175432389182656977305600 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))))) + ((q11EdgeS005G029082P06LogK : Rat) * L2.lo))) = N3.frac (277445945127) 1099511627776 := root129_rdn_cert (277445945127 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 : Nat) := by decide +kernel
  have hInt117 : ((277445945137 : Int)-1) * 6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 < (1536990224727019327246207764050776430026328484325845116021246305891488997151240834033728610612506315886799812875588696968092262975884905307906407950649065688675807 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1536990224727019327246207764050776430026328484325845116021246305891488997151240834033728610612506315886799812875588696968092262975884905307906407950649065688675807 : Int) * 1099511627776 ≤ (277445945137 : Int) * 6091055405521003130749200621183001043206385180377262726274732220693749353228638503482356015305972801981153980541273793225399949334842963382526297167547970931916800 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))))) + ((q11EdgeS005G029082P06LogUp - q11EdgeS005G029082P06LogDown) / q11EdgeS005G029082P06LogDown)) + ((q11EdgeS005G029082P06LogK : Rat) * L2.hi))) = N3.frac (277445945137) 1099511627776 := root129_rup_cert (277445945137 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G029082P06LogPositive.lo = N3.frac (277445945127) (1099511627776) := by simp only [q11EdgeS005G029082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G029082P06LogPositive.hi = N3.frac (277445945137) (1099511627776) := by simp only [q11EdgeS005G029082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (277445945127 : Int) * 1099511627776 = (277445945127 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))))) + ((q11EdgeS005G029082P06LogK : Rat) * L2.lo))) = q11EdgeS005G029082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (277445945137 : Int) * 1099511627776 = (277445945137 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P06LogY * q11EdgeS005G029082P06LogP6) / ((1 : Rat) - (q11EdgeS005G029082P06LogY ^ 2))))) + ((q11EdgeS005G029082P06LogUp - q11EdgeS005G029082P06LogDown) / q11EdgeS005G029082P06LogDown)) + ((q11EdgeS005G029082P06LogK : Rat) * L2.hi))) = q11EdgeS005G029082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G029082P06LogValue : QI := ⟨((277445945127 : Rat) / 1099511627776), ((277445945137 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P06LogValue_exact : logI q11EdgeS005G029082P06LogArgument = q11EdgeS005G029082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082P06LogArgument q11EdgeS005G029082P06LogK q11EdgeS005G029082P06LogPositive q11EdgeS005G029082P06LogValue q11EdgeS005G029082P06LogK_exact q11EdgeS005G029082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P06LogArgument = N3.frac (4766095063123553655454473111532433121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (4766095063123553655454473111532433121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P06LogPositive.lo = N3.frac (277445945127) (1099511627776) := by simp only [q11EdgeS005G029082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082P06LogPositive.hi = N3.frac (277445945137) (1099511627776) := by simp only [q11EdgeS005G029082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082P06LogValue.lo = N3.frac (277445945127) (1099511627776) := by simp only [q11EdgeS005G029082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082P06LogValue.hi = N3.frac (277445945137) (1099511627776) := by simp only [q11EdgeS005G029082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (277445945127 : Int) * 1099511627776 = (277445945127 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P06LogPositive.lo = q11EdgeS005G029082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (277445945137 : Int) * 1099511627776 = (277445945137 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082P06LogPositive.hi = q11EdgeS005G029082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082P06AtanMagnitude : Rat := ((631276401213297413 : Rat) / 362016882750000000)
def q11EdgeS005G029082P06AtanReduced : Rat := ((362016882750000000 : Rat) / 631276401213297413)
def q11EdgeS005G029082P06AtanRatio : Rat := ((92757364286702587 : Rat) / 1624569685176594826)
def q11EdgeS005G029082P06AtanDown : Rat := ((31389173861 : Rat) / 549755813888)
def q11EdgeS005G029082P06AtanUp : Rat := ((62778347723 : Rat) / 1099511627776)
def q11EdgeS005G029082P06AtanIndex : Nat := 2
theorem q11EdgeS005G029082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082P06AtanArgument = q11EdgeS005G029082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082P06AtanArgument = N3.frac (-631276401213297413) (362016882750000000) := by simp only [q11EdgeS005G029082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-631276401213297413 : Int) * 1 < (0 : Int) * 362016882750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082P06AtanArgument) = N3.frac (631276401213297413) (362016882750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-631276401213297413) (362016882750000000))
  have hBridge8 : q11EdgeS005G029082P06AtanMagnitude = N3.frac (631276401213297413) (362016882750000000) := by simp only [q11EdgeS005G029082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (631276401213297413 : Int) * 362016882750000000 = (631276401213297413 : Int) * 362016882750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082P06AtanArgument) = q11EdgeS005G029082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082P06AtanMagnitude = q11EdgeS005G029082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G029082P06AtanMagnitude = N3.frac (631276401213297413) (362016882750000000) := by simp only [q11EdgeS005G029082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 362016882750000000 < (631276401213297413 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 362016882750000000 * (631276401213297413 : Int) = (362016882750000000 : Int) * 1 * (631276401213297413 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082P06AtanMagnitude) = N3.frac (362016882750000000) (631276401213297413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082P06AtanReduced = N3.frac (362016882750000000) (631276401213297413) := by simp only [q11EdgeS005G029082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (362016882750000000 : Int) * 631276401213297413 = (362016882750000000 : Int) * 631276401213297413 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082P06AtanMagnitude) = q11EdgeS005G029082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082P06AtanIndex_exact : atIdx q11EdgeS005G029082P06AtanReduced = q11EdgeS005G029082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G029082P06AtanReduced = N3.frac (362016882750000000) (631276401213297413) := by simp only [q11EdgeS005G029082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (631276401213297413 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 631276401213297413 ≤ (362016882750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (631276401213297413 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 631276401213297413 ≤ (362016882750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (631276401213297413 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (362016882750000000 : Int) * 8 < (5 : Int) * 631276401213297413 := by decide +kernel
  have hBridge37 : q11EdgeS005G029082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G029082P06AtanIndex]
theorem q11EdgeS005G029082P06AtanRatio_exact : (q11EdgeS005G029082P06AtanReduced - (q11EdgeS005G029082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082P06AtanReduced * ((q11EdgeS005G029082P06AtanIndex : Rat) / 4)) = q11EdgeS005G029082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G029082P06AtanReduced = N3.frac (362016882750000000) (631276401213297413) := by simp only [q11EdgeS005G029082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G029082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G029082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1262552802426594826 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((362016882750000000 : Int) * 2 - (1 : Int) * 631276401213297413) * (1262552802426594826 : Int) = (92757364286702587 : Int) * 631276401213297413 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P06AtanReduced - ((q11EdgeS005G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (92757364286702587) (1262552802426594826) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (362016882750000000 : Int) * (1 : Int) * (631276401213297413 : Int) = (181008441375000000 : Int) * 631276401213297413 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P06AtanReduced * ((q11EdgeS005G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (181008441375000000) (631276401213297413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 631276401213297413 + (181008441375000000 : Int) * 1) * (631276401213297413 : Int) = (812284842588297413 : Int) * 1 * 631276401213297413 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082P06AtanReduced * ((q11EdgeS005G029082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (812284842588297413) (631276401213297413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1262552802426594826 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (631276401213297413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1624569685176594826 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (812284842588297413 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (92757364286702587 : Int) * 631276401213297413 * (1624569685176594826 : Int) = (92757364286702587 : Int) * 1262552802426594826 * (812284842588297413 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082P06AtanReduced - ((q11EdgeS005G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P06AtanReduced * ((q11EdgeS005G029082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92757364286702587) (1624569685176594826) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082P06AtanRatio = N3.frac (92757364286702587) (1624569685176594826) := by simp only [q11EdgeS005G029082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1624569685176594826 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1624569685176594826 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (92757364286702587 : Int) * 1624569685176594826 = (92757364286702587 : Int) * 1624569685176594826 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082P06AtanReduced - ((q11EdgeS005G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P06AtanReduced * ((q11EdgeS005G029082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082P06AtanDown_exact : rdn q11EdgeS005G029082P06AtanRatio = q11EdgeS005G029082P06AtanDown := by
  have hBridge1 : q11EdgeS005G029082P06AtanRatio = N3.frac (92757364286702587) (1624569685176594826) := by simp only [q11EdgeS005G029082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1624569685176594826 : Nat) := by decide +kernel
  have hInt3 : (62778347722 : Int) * 1624569685176594826 ≤ (92757364286702587 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (92757364286702587 : Int) * 1099511627776 < ((62778347722 : Int)+1) * 1624569685176594826 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082P06AtanRatio) = N3.frac (62778347722) 1099511627776 := root129_rdn_cert (62778347722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62778347722 : Int) * 549755813888 = (31389173861 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082P06AtanRatio) = q11EdgeS005G029082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082P06AtanUp_exact : rup q11EdgeS005G029082P06AtanRatio = q11EdgeS005G029082P06AtanUp := by
  have hBridge1 : q11EdgeS005G029082P06AtanRatio = N3.frac (92757364286702587) (1624569685176594826) := by simp only [q11EdgeS005G029082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1624569685176594826 : Nat) := by decide +kernel
  have hInt3 : ((62778347723 : Int)-1) * 1624569685176594826 < (92757364286702587 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (92757364286702587 : Int) * 1099511627776 ≤ (62778347723 : Int) * 1624569685176594826 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082P06AtanRatio) = N3.frac (62778347723) 1099511627776 := root129_rup_cert (62778347723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P06AtanUp = N3.frac (62778347723) (1099511627776) := by simp only [q11EdgeS005G029082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62778347723 : Int) * 1099511627776 = (62778347723 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082P06AtanRatio) = q11EdgeS005G029082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082P06AtanH0 : Rat := ((8728312304741785457720133553682948148393384698570565760246298687110330878479149089297619723614456701444442541966738096477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G029082P06AtanH1 : Rat := ((9618166514982966303533891052108852786711364984798710486037232555834055337011660760684900569135323 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G029082P06AtanH2 : Rat := ((19087203881058922977684273592472313112499916802004356481006455656625219117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G029082P06AtanH3 : Rat := ((9020173273653011551894828746378315669555505989199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G029082P06AtanH4 : Rat := ((3315678481819145459616095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G029082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P06AtanP1 : Rat := ((985280235676085647321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G029082P06AtanP2 : Rat := ((970777142813922876402215803383455594477041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G029082P06AtanP3 : Rat := ((956487532060658985937233052622127270227643296158504136957657161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G029082P06AtanP4 : Rat := ((942408261009963612186795048882506567267468662235128462221721014693586916262276115681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G029082P06AtanP5 : Rat := ((928536233510986984342433463635757292978422121586223177165324636548499315893603395641620034518026363740601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G029082P06AtanP6 : Rat := ((914868398987490151509133011397662719819296681471035712917705555799186767596990003851625878696237478568777050694143030014579921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G029082P06AtanH6_exact : hsum (-q11EdgeS005G029082P06AtanDown ^ 2) 6 0 = q11EdgeS005G029082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge8 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (-985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082P06AtanH5_exact : hsum (-q11EdgeS005G029082P06AtanDown ^ 2) 5 1 = q11EdgeS005G029082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge8 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (-985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-985280235676085647321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH6)) = q11EdgeS005G029082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P06AtanDown ^ 2) 5 0 q11EdgeS005G029082P06AtanH6 q11EdgeS005G029082P06AtanH5 q11EdgeS005G029082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_deecfdaefa49668f : q11EdgeS005G029082P06AtanH4 = N3.frac (3315678481819145459616095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanH4_exact : hsum (-q11EdgeS005G029082P06AtanDown ^ 2) 4 2 = q11EdgeS005G029082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge8 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (-985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P06AtanH4 = N3.frac (3315678481819145459616095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_deecfdaefa49668f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-985280235676085647321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-985280235676085647321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH5) = N3.frac (-985280235676085647321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-985280235676085647321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315678481819145459616095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH5)) = N3.frac (3315678481819145459616095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315678481819145459616095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315678481819145459616095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH5)) = q11EdgeS005G029082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P06AtanDown ^ 2) 4 1 q11EdgeS005G029082P06AtanH5 q11EdgeS005G029082P06AtanH4 q11EdgeS005G029082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_788a48365a52690f : q11EdgeS005G029082P06AtanH3 = N3.frac (9020173273653011551894828746378315669555505989199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanH3_exact : hsum (-q11EdgeS005G029082P06AtanDown ^ 2) 3 3 = q11EdgeS005G029082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge8 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (-985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P06AtanH3 = N3.frac (9020173273653011551894828746378315669555505989199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_788a48365a52690f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P06AtanH4 = N3.frac (3315678481819145459616095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_deecfdaefa49668f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-985280235676085647321 : Int) * (3315678481819145459616095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3266872475992893498638736579097930652225231495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH4) = N3.frac (-3266872475992893498638736579097930652225231495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3266872475992893498638736579097930652225231495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9020173273653011551894828746378315669555505989199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH4)) = N3.frac (9020173273653011551894828746378315669555505989199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9020173273653011551894828746378315669555505989199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9020173273653011551894828746378315669555505989199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH4)) = q11EdgeS005G029082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P06AtanDown ^ 2) 3 2 q11EdgeS005G029082P06AtanH4 q11EdgeS005G029082P06AtanH3 q11EdgeS005G029082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4fe1ab3f9dc22b0e : q11EdgeS005G029082P06AtanH2 = N3.frac (19087203881058922977684273592472313112499916802004356481006455656625219117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanH2_exact : hsum (-q11EdgeS005G029082P06AtanDown ^ 2) 2 4 = q11EdgeS005G029082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge8 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (-985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P06AtanH2 = N3.frac (19087203881058922977684273592472313112499916802004356481006455656625219117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4fe1ab3f9dc22b0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P06AtanH3 = N3.frac (9020173273653011551894828746378315669555505989199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_788a48365a52690f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-985280235676085647321 : Int) * (9020173273653011551894828746378315669555505989199 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8887398448903968216973931551920288338911453770391009980812298349285879 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH3) = N3.frac (-8887398448903968216973931551920288338911453770391009980812298349285879) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8887398448903968216973931551920288338911453770391009980812298349285879 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19087203881058922977684273592472313112499916802004356481006455656625219117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH3)) = N3.frac (19087203881058922977684273592472313112499916802004356481006455656625219117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19087203881058922977684273592472313112499916802004356481006455656625219117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19087203881058922977684273592472313112499916802004356481006455656625219117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH3)) = q11EdgeS005G029082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P06AtanDown ^ 2) 2 3 q11EdgeS005G029082P06AtanH3 q11EdgeS005G029082P06AtanH2 q11EdgeS005G029082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bfb607f7f8a17215 : q11EdgeS005G029082P06AtanH1 = N3.frac (9618166514982966303533891052108852786711364984798710486037232555834055337011660760684900569135323) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanH1_exact : hsum (-q11EdgeS005G029082P06AtanDown ^ 2) 1 5 = q11EdgeS005G029082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge8 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (-985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P06AtanH1 = N3.frac (9618166514982966303533891052108852786711364984798710486037232555834055337011660760684900569135323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bfb607f7f8a17215
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P06AtanH2 = N3.frac (19087203881058922977684273592472313112499916802004356481006455656625219117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4fe1ab3f9dc22b0e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-985280235676085647321 : Int) * (19087203881058922977684273592472313112499916802004356481006455656625219117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-18806244738327232271773286273306167843805809427594003372271573207600066412713595864010409035557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH2) = N3.frac (-18806244738327232271773286273306167843805809427594003372271573207600066412713595864010409035557) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-18806244738327232271773286273306167843805809427594003372271573207600066412713595864010409035557 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9618166514982966303533891052108852786711364984798710486037232555834055337011660760684900569135323 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH2)) = N3.frac (9618166514982966303533891052108852786711364984798710486037232555834055337011660760684900569135323) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9618166514982966303533891052108852786711364984798710486037232555834055337011660760684900569135323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9618166514982966303533891052108852786711364984798710486037232555834055337011660760684900569135323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH2)) = q11EdgeS005G029082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P06AtanDown ^ 2) 1 4 q11EdgeS005G029082P06AtanH2 q11EdgeS005G029082P06AtanH1 q11EdgeS005G029082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb6911ece135bc26 : q11EdgeS005G029082P06AtanH0 = N3.frac (8728312304741785457720133553682948148393384698570565760246298687110330878479149089297619723614456701444442541966738096477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanH0_exact : hsum (-q11EdgeS005G029082P06AtanDown ^ 2) 0 6 = q11EdgeS005G029082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge8 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (-985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P06AtanH0 = N3.frac (8728312304741785457720133553682948148393384698570565760246298687110330878479149089297619723614456701444442541966738096477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb6911ece135bc26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P06AtanH1 = N3.frac (9618166514982966303533891052108852786711364984798710486037232555834055337011660760684900569135323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bfb607f7f8a17215
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-985280235676085647321 : Int) * (9618166514982966303533891052108852786711364984798710486037232555834055337011660760684900569135323 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-9476589370654252394866378924899649021098282047851692837914858215200381568072335889607961068822191060835281163701419683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH1) = N3.frac (-9476589370654252394866378924899649021098282047851692837914858215200381568072335889607961068822191060835281163701419683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-9476589370654252394866378924899649021098282047851692837914858215200381568072335889607961068822191060835281163701419683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728312304741785457720133553682948148393384698570565760246298687110330878479149089297619723614456701444442541966738096477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH1)) = N3.frac (8728312304741785457720133553682948148393384698570565760246298687110330878479149089297619723614456701444442541966738096477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728312304741785457720133553682948148393384698570565760246298687110330878479149089297619723614456701444442541966738096477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728312304741785457720133553682948148393384698570565760246298687110330878479149089297619723614456701444442541966738096477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P06AtanDown ^ 2)) * q11EdgeS005G029082P06AtanH1)) = q11EdgeS005G029082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P06AtanDown ^ 2) 0 5 q11EdgeS005G029082P06AtanH1 q11EdgeS005G029082P06AtanH0 q11EdgeS005G029082P06AtanH1_exact hBridge33
theorem q11EdgeS005G029082P06AtanP0_exact : (q11EdgeS005G029082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G029082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1bbf0049e2dfa1b5 : q11EdgeS005G029082P06AtanP1 = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanP1_exact : (q11EdgeS005G029082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G029082P06AtanP1 = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1bbf0049e2dfa1b5
  have hBridge2 : q11EdgeS005G029082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge10 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (985280235676085647321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P06AtanP0 * (q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (985280235676085647321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (985280235676085647321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P06AtanP0 * (q11EdgeS005G029082P06AtanDown ^ 2)) = q11EdgeS005G029082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06AtanDown ^ 2) 0 q11EdgeS005G029082P06AtanP0 q11EdgeS005G029082P06AtanP1 q11EdgeS005G029082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0463a048ac44180 : q11EdgeS005G029082P06AtanP2 = N3.frac (970777142813922876402215803383455594477041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanP2_exact : (q11EdgeS005G029082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G029082P06AtanP2 = N3.frac (970777142813922876402215803383455594477041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0463a048ac44180
  have hBridge2 : q11EdgeS005G029082P06AtanP1 = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1bbf0049e2dfa1b5
  have hBridge3 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge10 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (985280235676085647321 : Int) * (985280235676085647321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (970777142813922876402215803383455594477041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P06AtanP1 * (q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (970777142813922876402215803383455594477041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (970777142813922876402215803383455594477041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (970777142813922876402215803383455594477041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P06AtanP1 * (q11EdgeS005G029082P06AtanDown ^ 2)) = q11EdgeS005G029082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06AtanDown ^ 2) 1 q11EdgeS005G029082P06AtanP1 q11EdgeS005G029082P06AtanP2 q11EdgeS005G029082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83fc1720b0f019e6 : q11EdgeS005G029082P06AtanP3 = N3.frac (956487532060658985937233052622127270227643296158504136957657161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanP3_exact : (q11EdgeS005G029082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G029082P06AtanP3 = N3.frac (956487532060658985937233052622127270227643296158504136957657161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83fc1720b0f019e6
  have hBridge2 : q11EdgeS005G029082P06AtanP2 = N3.frac (970777142813922876402215803383455594477041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0463a048ac44180
  have hBridge3 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge10 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (970777142813922876402215803383455594477041 : Int) * (985280235676085647321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (956487532060658985937233052622127270227643296158504136957657161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P06AtanP2 * (q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (956487532060658985937233052622127270227643296158504136957657161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (956487532060658985937233052622127270227643296158504136957657161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (956487532060658985937233052622127270227643296158504136957657161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P06AtanP2 * (q11EdgeS005G029082P06AtanDown ^ 2)) = q11EdgeS005G029082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06AtanDown ^ 2) 2 q11EdgeS005G029082P06AtanP2 q11EdgeS005G029082P06AtanP3 q11EdgeS005G029082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac34ee676e243470 : q11EdgeS005G029082P06AtanP4 = N3.frac (942408261009963612186795048882506567267468662235128462221721014693586916262276115681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanP4_exact : (q11EdgeS005G029082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G029082P06AtanP4 = N3.frac (942408261009963612186795048882506567267468662235128462221721014693586916262276115681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac34ee676e243470
  have hBridge2 : q11EdgeS005G029082P06AtanP3 = N3.frac (956487532060658985937233052622127270227643296158504136957657161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83fc1720b0f019e6
  have hBridge3 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge10 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (956487532060658985937233052622127270227643296158504136957657161 : Int) * (985280235676085647321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (942408261009963612186795048882506567267468662235128462221721014693586916262276115681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P06AtanP3 * (q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (942408261009963612186795048882506567267468662235128462221721014693586916262276115681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (942408261009963612186795048882506567267468662235128462221721014693586916262276115681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (942408261009963612186795048882506567267468662235128462221721014693586916262276115681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P06AtanP3 * (q11EdgeS005G029082P06AtanDown ^ 2)) = q11EdgeS005G029082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06AtanDown ^ 2) 3 q11EdgeS005G029082P06AtanP3 q11EdgeS005G029082P06AtanP4 q11EdgeS005G029082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f06e6d5d8f70eedd : q11EdgeS005G029082P06AtanP5 = N3.frac (928536233510986984342433463635757292978422121586223177165324636548499315893603395641620034518026363740601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanP5_exact : (q11EdgeS005G029082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G029082P06AtanP5 = N3.frac (928536233510986984342433463635757292978422121586223177165324636548499315893603395641620034518026363740601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f06e6d5d8f70eedd
  have hBridge2 : q11EdgeS005G029082P06AtanP4 = N3.frac (942408261009963612186795048882506567267468662235128462221721014693586916262276115681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac34ee676e243470
  have hBridge3 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge10 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (942408261009963612186795048882506567267468662235128462221721014693586916262276115681 : Int) * (985280235676085647321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (928536233510986984342433463635757292978422121586223177165324636548499315893603395641620034518026363740601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P06AtanP4 * (q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (928536233510986984342433463635757292978422121586223177165324636548499315893603395641620034518026363740601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (928536233510986984342433463635757292978422121586223177165324636548499315893603395641620034518026363740601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (928536233510986984342433463635757292978422121586223177165324636548499315893603395641620034518026363740601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P06AtanP4 * (q11EdgeS005G029082P06AtanDown ^ 2)) = q11EdgeS005G029082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06AtanDown ^ 2) 4 q11EdgeS005G029082P06AtanP4 q11EdgeS005G029082P06AtanP5 q11EdgeS005G029082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e40ade2dca9563d3 : q11EdgeS005G029082P06AtanP6 = N3.frac (914868398987490151509133011397662719819296681471035712917705555799186767596990003851625878696237478568777050694143030014579921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanP6_exact : (q11EdgeS005G029082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G029082P06AtanP6 = N3.frac (914868398987490151509133011397662719819296681471035712917705555799186767596990003851625878696237478568777050694143030014579921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e40ade2dca9563d3
  have hBridge2 : q11EdgeS005G029082P06AtanP5 = N3.frac (928536233510986984342433463635757292978422121586223177165324636548499315893603395641620034518026363740601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f06e6d5d8f70eedd
  have hBridge3 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31389173861 : Int) * (31389173861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (985280235676085647321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P06AtanDown ^ 2) = (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanDown) := pow_two q11EdgeS005G029082P06AtanDown
  have hBridge10 : (q11EdgeS005G029082P06AtanDown ^ 2) = N3.frac (985280235676085647321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (928536233510986984342433463635757292978422121586223177165324636548499315893603395641620034518026363740601 : Int) * (985280235676085647321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (914868398987490151509133011397662719819296681471035712917705555799186767596990003851625878696237478568777050694143030014579921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P06AtanP5 * (q11EdgeS005G029082P06AtanDown ^ 2)) = N3.frac (914868398987490151509133011397662719819296681471035712917705555799186767596990003851625878696237478568777050694143030014579921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (914868398987490151509133011397662719819296681471035712917705555799186767596990003851625878696237478568777050694143030014579921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (914868398987490151509133011397662719819296681471035712917705555799186767596990003851625878696237478568777050694143030014579921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P06AtanP5 * (q11EdgeS005G029082P06AtanDown ^ 2)) = q11EdgeS005G029082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P06AtanDown ^ 2) 5 q11EdgeS005G029082P06AtanP5 q11EdgeS005G029082P06AtanP6 q11EdgeS005G029082P06AtanP5_exact hBridge19
def q11EdgeS005G029082P06AtanSeries : QI := ⟨((1076448301542507806400884885724894816588983646216189781950496898750490646811082565625426462508919863783561707653089400295956439358187365018917980473223570019 : Rat) / (45045 * 2 ^ 507)), ((1076448301559673430635146148319493822925834406311079662135031287143806126209379985950943259102473323549589723387116534368911701187106951754176861428189470109 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G029082P06AtanShifted : QI := ⟨((937189167896052978807827494836935398676774700923909015358653175834239061560295652650428554116164014551962038539028334400548952219922274880754434806611109052308536610756339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((187437833579538004061071397390123863054547788556693244460288431920477663474758040334697503597271340434188332449580342997550768651320783625486385493504303114131658942085993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G029082P06AtanPositive : QI := ⟨((378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103 : Rat) / (859165191650390625 * 2 ^ 507)), ((1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G029082P06AtanValue : QI := ⟨((-577306313787 : Rat) / 549755813888), ((-288653156893 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9c427246f3cd95b4 : q11EdgeS005G029082P06AtanSeries.lo = N3.frac (1076448301542507806400884885724894816588983646216189781950496898750490646811082565625426462508919863783561707653089400295956439358187365018917980473223570019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21fa840ce276fe76 : q11EdgeS005G029082P06AtanSeries.hi = N3.frac (1076448301559673430635146148319493822925834406311079662135031287143806126209379985950943259102473323549589723387116534368911701187106951754176861428189470109) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanSeries_exact : atser q11EdgeS005G029082P06AtanRatio = q11EdgeS005G029082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082P06AtanRatio q11EdgeS005G029082P06AtanDown q11EdgeS005G029082P06AtanUp q11EdgeS005G029082P06AtanH0 q11EdgeS005G029082P06AtanP6 q11EdgeS005G029082P06AtanSeries
    q11EdgeS005G029082P06AtanDown_exact q11EdgeS005G029082P06AtanUp_exact q11EdgeS005G029082P06AtanH0_exact q11EdgeS005G029082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P06AtanDown = N3.frac (31389173861) (549755813888) := by simp only [q11EdgeS005G029082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P06AtanUp = N3.frac (62778347723) (1099511627776) := by simp only [q11EdgeS005G029082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P06AtanH0 = N3.frac (8728312304741785457720133553682948148393384698570565760246298687110330878479149089297619723614456701444442541966738096477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb6911ece135bc26
  have hBridge7 : q11EdgeS005G029082P06AtanP6 = N3.frac (914868398987490151509133011397662719819296681471035712917705555799186767596990003851625878696237478568777050694143030014579921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e40ade2dca9563d3
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (31389173861 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31389173861 : Int) * (8728312304741785457720133553682948148393384698570565760246298687110330878479149089297619723614456701444442541966738096477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (273974512446645518443938736796693836300967980125688566825504711671442215633818874027302799877996948734696176782018730989368744587697 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanH0) = N3.frac (273974512446645518443938736796693836300967980125688566825504711671442215633818874027302799877996948734696176782018730989368744587697) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31389173861 : Int) * (914868398987490151509133011397662719819296681471035712917705555799186767596990003851625878696237478568777050694143030014579921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (28716963235753044729745407624135729721446034037434677228513943276186310250512520411177744353923094221339604290385266303528990505148644981 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanP6) = N3.frac (28716963235753044729745407624135729721446034037434677228513943276186310250512520411177744353923094221339604290385266303528990505148644981) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (28716963235753044729745407624135729721446034037434677228513943276186310250512520411177744353923094221339604290385266303528990505148644981 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (28716963235753044729745407624135729721446034037434677228513943276186310250512520411177744353923094221339604290385266303528990505148644981 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanP6) / (13 : Rat)) = N3.frac (28716963235753044729745407624135729721446034037434677228513943276186310250512520411177744353923094221339604290385266303528990505148644981) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((273974512446645518443938736796693836300967980125688566825504711671442215633818874027302799877996948734696176782018730989368744587697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (28716963235753044729745407624135729721446034037434677228513943276186310250512520411177744353923094221339604290385266303528990505148644981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1076448301542507806400884885724894816588983646216189781950496898750490646811082565625426462508919863783561707653089400295956439358187365018917980473223570019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanH0) - ((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanP6) / (13 : Rat))) = N3.frac (1076448301542507806400884885724894816588983646216189781950496898750490646811082565625426462508919863783561707653089400295956439358187365018917980473223570019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((273974512446645518443938736796693836300967980125688566825504711671442215633818874027302799877996948734696176782018730989368744587697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (28716963235753044729745407624135729721446034037434677228513943276186310250512520411177744353923094221339604290385266303528990505148644981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1076448301542508005409440109493494793724658481476796751571512778172803840412709469596556498560686313245330080340132354179414171728082848474822181153333288349 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanH0) + ((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanP6) / (13 : Rat))) = N3.frac (1076448301542508005409440109493494793724658481476796751571512778172803840412709469596556498560686313245330080340132354179414171728082848474822181153333288349) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((62778347723 : Int) * 549755813888 - (31389173861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082P06AtanUp - q11EdgeS005G029082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1076448301542508005409440109493494793724658481476796751571512778172803840412709469596556498560686313245330080340132354179414171728082848474822181153333288349 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1076448301559673430635146148319493822925834406311079662135031287143806126209379985950943259102473323549589723387116534368911701187106951754176861428189470109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanH0) + ((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P06AtanUp - q11EdgeS005G029082P06AtanDown)) = N3.frac (1076448301559673430635146148319493822925834406311079662135031287143806126209379985950943259102473323549589723387116534368911701187106951754176861428189470109) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082P06AtanSeries.lo = N3.frac (1076448301542507806400884885724894816588983646216189781950496898750490646811082565625426462508919863783561707653089400295956439358187365018917980473223570019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c427246f3cd95b4
  have hBridge52 : q11EdgeS005G029082P06AtanSeries.hi = N3.frac (1076448301559673430635146148319493822925834406311079662135031287143806126209379985950943259102473323549589723387116534368911701187106951754176861428189470109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21fa840ce276fe76
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1076448301542507806400884885724894816588983646216189781950496898750490646811082565625426462508919863783561707653089400295956439358187365018917980473223570019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1076448301542507806400884885724894816588983646216189781950496898750490646811082565625426462508919863783561707653089400295956439358187365018917980473223570019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanH0) - ((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanP6) / (13 : Rat))) = q11EdgeS005G029082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1076448301559673430635146148319493822925834406311079662135031287143806126209379985950943259102473323549589723387116534368911701187106951754176861428189470109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1076448301559673430635146148319493822925834406311079662135031287143806126209379985950943259102473323549589723387116534368911701187106951754176861428189470109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanH0) + ((q11EdgeS005G029082P06AtanDown * q11EdgeS005G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P06AtanUp - q11EdgeS005G029082P06AtanDown)) = q11EdgeS005G029082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cb0badd7d3cff072 : q11EdgeS005G029082P06AtanShifted.lo = N3.frac (937189167896052978807827494836935398676774700923909015358653175834239061560295652650428554116164014551962038539028334400548952219922274880754434806611109052308536610756339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_978c6bb1ef926dce : q11EdgeS005G029082P06AtanShifted.hi = N3.frac (187437833579538004061071397390123863054547788556693244460288431920477663474758040334697503597271340434188332449580342997550768651320783625486385493504303114131658942085993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanShifted_exact : atanS q11EdgeS005G029082P06AtanReduced = q11EdgeS005G029082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082P06AtanReduced q11EdgeS005G029082P06AtanRatio q11EdgeS005G029082P06AtanIndex q11EdgeS005G029082P06AtanSeries q11EdgeS005G029082P06AtanShifted
    q11EdgeS005G029082P06AtanIndex_exact q11EdgeS005G029082P06AtanRatio_exact q11EdgeS005G029082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P06AtanSeries.lo = N3.frac (1076448301542507806400884885724894816588983646216189781950496898750490646811082565625426462508919863783561707653089400295956439358187365018917980473223570019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c427246f3cd95b4
  have hBridge9 : q11EdgeS005G029082P06AtanSeries.hi = N3.frac (1076448301559673430635146148319493822925834406311079662135031287143806126209379985950943259102473323549589723387116534368911701187106951754176861428189470109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21fa840ce276fe76
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1076448301542507806400884885724894816588983646216189781950496898750490646811082565625426462508919863783561707653089400295956439358187365018917980473223570019 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (937189167896052978807827494836935398676774700923909015358653175834239061560295652650428554116164014551962038539028334400548952219922274880754434806611109052308536610756339 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G029082P06AtanSeries.lo) = N3.frac (937189167896052978807827494836935398676774700923909015358653175834239061560295652650428554116164014551962038539028334400548952219922274880754434806611109052308536610756339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1076448301559673430635146148319493822925834406311079662135031287143806126209379985950943259102473323549589723387116534368911701187106951754176861428189470109 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (187437833579538004061071397390123863054547788556693244460288431920477663474758040334697503597271340434188332449580342997550768651320783625486385493504303114131658942085993 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G029082P06AtanSeries.hi) = N3.frac (187437833579538004061071397390123863054547788556693244460288431920477663474758040334697503597271340434188332449580342997550768651320783625486385493504303114131658942085993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082P06AtanShifted.lo = N3.frac (937189167896052978807827494836935398676774700923909015358653175834239061560295652650428554116164014551962038539028334400548952219922274880754434806611109052308536610756339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb0badd7d3cff072
  have hBridge21 : q11EdgeS005G029082P06AtanShifted.hi = N3.frac (187437833579538004061071397390123863054547788556693244460288431920477663474758040334697503597271340434188332449580342997550768651320783625486385493504303114131658942085993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_978c6bb1ef926dce
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (937189167896052978807827494836935398676774700923909015358653175834239061560295652650428554116164014551962038539028334400548952219922274880754434806611109052308536610756339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (937189167896052978807827494836935398676774700923909015358653175834239061560295652650428554116164014551962038539028334400548952219922274880754434806611109052308536610756339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G029082P06AtanSeries.lo) = q11EdgeS005G029082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (187437833579538004061071397390123863054547788556693244460288431920477663474758040334697503597271340434188332449580342997550768651320783625486385493504303114131658942085993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (187437833579538004061071397390123863054547788556693244460288431920477663474758040334697503597271340434188332449580342997550768651320783625486385493504303114131658942085993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G029082P06AtanSeries.hi) = q11EdgeS005G029082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2a73857c0eebbfb5 : q11EdgeS005G029082P06AtanPositive.lo = N3.frac (378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d0c738d26289f6b : q11EdgeS005G029082P06AtanPositive.hi = N3.frac (1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P06AtanPositive_exact : atanP q11EdgeS005G029082P06AtanMagnitude = q11EdgeS005G029082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082P06AtanMagnitude q11EdgeS005G029082P06AtanReduced q11EdgeS005G029082P06AtanShifted q11EdgeS005G029082P06AtanPositive
    q11EdgeS005G029082P06AtanReduced_exact q11EdgeS005G029082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P06AtanMagnitude = N3.frac (631276401213297413) (362016882750000000) := by simp only [q11EdgeS005G029082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 362016882750000000 < (631276401213297413 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082P06AtanShifted.lo = N3.frac (937189167896052978807827494836935398676774700923909015358653175834239061560295652650428554116164014551962038539028334400548952219922274880754434806611109052308536610756339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cb0badd7d3cff072
  have hBridge24 : q11EdgeS005G029082P06AtanShifted.hi = N3.frac (187437833579538004061071397390123863054547788556693244460288431920477663474758040334697503597271340434188332449580342997550768651320783625486385493504303114131658942085993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_978c6bb1ef926dce
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (187437833579538004061071397390123863054547788556693244460288431920477663474758040334697503597271340434188332449580342997550768651320783625486385493504303114131658942085993 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P06AtanShifted.hi) = N3.frac (378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (937189167896052978807827494836935398676774700923909015358653175834239061560295652650428554116164014551962038539028334400548952219922274880754434806611109052308536610756339 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P06AtanShifted.lo) = N3.frac (1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082P06AtanPositive.lo = N3.frac (378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a73857c0eebbfb5
  have hBridge46 : q11EdgeS005G029082P06AtanPositive.hi = N3.frac (1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d0c738d26289f6b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P06AtanShifted.hi) = q11EdgeS005G029082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P06AtanShifted.lo) = q11EdgeS005G029082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082P06AtanValue_exact : atanI q11EdgeS005G029082P06AtanArgument = q11EdgeS005G029082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082P06AtanArgument q11EdgeS005G029082P06AtanMagnitude q11EdgeS005G029082P06AtanPositive q11EdgeS005G029082P06AtanValue
    q11EdgeS005G029082P06AtanMagnitude_exact q11EdgeS005G029082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P06AtanArgument = N3.frac (-631276401213297413) (362016882750000000) := by simp only [q11EdgeS005G029082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-631276401213297413 : Int) * 1 < (0 : Int) * 362016882750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P06AtanPositive.lo = N3.frac (378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a73857c0eebbfb5
  have hBridge10 : q11EdgeS005G029082P06AtanPositive.hi = N3.frac (1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d0c738d26289f6b
  have hBridge11 : (-q11EdgeS005G029082P06AtanPositive.hi) = N3.frac (-1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1154612627574 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 603131562971497179864758218441749936069975153627029069528732245515165268161705900926644909332510657439280773561157584326077595389087565497258871191583183422241200043720704 rfl
  have hInt14 : (-1890126869513675650348263028580024966581624332142341736569274271328190391675280407218535205787328616569746369255437396897016973171068333896883366418873467108400510202571021 : Int) * 1099511627776 < ((-1154612627574 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1196793729175496356936317585923474719833328569078169336749037037637793067520039281259840702347425289324167599077098560676488216636173756891500693325792816577758799956279295 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082P06AtanPositive.hi)) = N3.frac (-1154612627574) 1099511627776 := root129_rdn_cert (-1154612627574 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082P06AtanPositive.lo) = N3.frac (-378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1154612627572 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (-378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120630488481042027753101292403940169457211331656137906097631910819637000866992401752082273628136963086042495832596779237238728605148564158141108564005446446035013124227071 rfl
  have hInt19 : (-378025373902407721768346782001121216460330942252191681269393753789303028766079402355942290047745440607966863497632867315198968054239081985038608939567350795621390856062103 : Int) * 1099511627776 ≤ (-1154612627572 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 239354569948356679607113868469104761723449412884901775157921945810954666269356634685214848707850226266647178695054449763274433799903700319610804339469753553964986875772928 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082P06AtanPositive.lo)) = N3.frac (-1154612627572) 1099511627776 := root129_rup_cert (-1154612627572 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P06AtanValue.lo = N3.frac (-577306313787) (549755813888) := by simp only [q11EdgeS005G029082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082P06AtanValue.hi = N3.frac (-288653156893) (274877906944) := by simp only [q11EdgeS005G029082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1154612627574 : Int) * 549755813888 = (-577306313787 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082P06AtanPositive.hi)) = q11EdgeS005G029082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1154612627572 : Int) * 274877906944 = (-288653156893 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082P06AtanPositive.lo)) = q11EdgeS005G029082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082P06 : EV := ⟨⟨((73479034417 : Rat) / 274877906944), ((293916137675 : Rat) / 1099511627776)⟩, ⟨((277445945127 : Rat) / 2199023255552), ((277445945137 : Rat) / 2199023255552)⟩, ⟨((-577306313787 : Rat) / 549755813888), ((-288653156893 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G029082P06AtU_exact : edge q11EdgeS005G029082P06U q11EdgeS005G029082Y = q11EdgeS005G029082P06 := by
  refine q11Edge082_exact q11EdgeS005G029082P06U q11EdgeS005G029082Y q11EdgeS005G029082P06LogArgument q11EdgeS005G029082P06AtanArgument q11EdgeS005G029082P06LogValue q11EdgeS005G029082P06AtanValue q11EdgeS005G029082P06
    q11EdgeS005G029082P06LogArgument_exact q11EdgeS005G029082P06AtanArgument_exact q11EdgeS005G029082P06LogValue_exact q11EdgeS005G029082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P06U = N3.frac (-1893829203639892239) (1924364635402445000) := by simp only [q11EdgeS005G029082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1924364635402445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1893829203639892239 : Int) * 1 < (0 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082P06LogValue.lo = N3.frac (277445945127) (1099511627776) := by simp only [q11EdgeS005G029082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082P06LogValue.hi = N3.frac (277445945137) (1099511627776) := by simp only [q11EdgeS005G029082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (277445945127 : Int) * (2199023255552 : Int) = (277445945127 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.lo) = N3.frac (277445945127) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (277445945137 : Int) * (2199023255552 : Int) = (277445945137 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.hi) = N3.frac (277445945137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082P06AtanValue.lo = N3.frac (-577306313787) (549755813888) := by simp only [q11EdgeS005G029082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082P06AtanValue.hi = N3.frac (-288653156893) (274877906944) := by simp only [q11EdgeS005G029082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((277445945137 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1921577310415 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1921577310415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (846344517082364423520124928000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1893829203639892239 : Int) * (-1921577310415 : Int) * (846344517082364423520124928000 : Int) = (727827845503145091363610473837 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.hi) - (1 : Rat))) = N3.frac (727827845503145091363610473837) (846344517082364423520124928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-577306313787 : Int) * (13224133079411944117501952 : Int) = (-7837298704089865780284375 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082P06AtanValue.lo) = N3.frac (-7837298704089865780284375) (13224133079411944117501952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (846344517082364423520124928000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (846344517082364423520124928000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((727827845503145091363610473837 : Int) * 13224133079411944117501952 + (-7837298704089865780284375 : Int) * 846344517082364423520124928000) * (846344517082364423520124928000 : Int) = (226240728441393681425410473837 : Int) * 846344517082364423520124928000 * 13224133079411944117501952 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P06AtanValue.lo)) = N3.frac (226240728441393681425410473837) (846344517082364423520124928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((277445945127 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1921577310425 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1921577310425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (169268903416472884704024985600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1893829203639892239 : Int) * (-1921577310425 : Int) * (169268903416472884704024985600 : Int) = (145565569101386549954178051663 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.lo) - (1 : Rat))) = N3.frac (145565569101386549954178051663) (169268903416472884704024985600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6612066539705972058750976 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-288653156893 : Int) * (6612066539705972058750976 : Int) = (-3918649352038145073590625 : Int) * 384872927080489 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082P06AtanValue.hi) = N3.frac (-3918649352038145073590625) (6612066539705972058750976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (169268903416472884704024985600 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6612066539705972058750976 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (169268903416472884704024985600 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((145565569101386549954178051663 : Int) * 6612066539705972058750976 + (-3918649352038145073590625 : Int) * 169268903416472884704024985600) * (169268903416472884704024985600 : Int) = (45248145689210036070258051663 : Int) * 169268903416472884704024985600 * 6612066539705972058750976 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P06AtanValue.hi)) = N3.frac (45248145689210036070258051663) (169268903416472884704024985600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (846344517082364423520124928000 : Nat) := by decide +kernel
  have hInt79 : (293916137668 : Int) * 846344517082364423520124928000 ≤ (226240728441393681425410473837 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (226240728441393681425410473837 : Int) * 1099511627776 < ((293916137668 : Int)+1) * 846344517082364423520124928000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P06AtanValue.lo))) = N3.frac (293916137668) 1099511627776 := root129_rdn_cert (293916137668 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (169268903416472884704024985600 : Nat) := by decide +kernel
  have hInt83 : ((293916137675 : Int)-1) * 169268903416472884704024985600 < (45248145689210036070258051663 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (45248145689210036070258051663 : Int) * 1099511627776 ≤ (293916137675 : Int) * 169268903416472884704024985600 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P06AtanValue.hi))) = N3.frac (293916137675) 1099511627776 := root129_rup_cert (293916137675 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082P06.g.lo = N3.frac (73479034417) (274877906944) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (293916137668 : Int) * 274877906944 = (73479034417 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P06AtanValue.lo))) = q11EdgeS005G029082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082P06.g.hi = N3.frac (293916137675) (1099511627776) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (293916137675 : Int) * 1099511627776 = (293916137675 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P06AtanValue.hi))) = q11EdgeS005G029082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082P06.l.lo = N3.frac (277445945127) (2199023255552) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (277445945127 : Int) * 2199023255552 = (277445945127 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.lo) = q11EdgeS005G029082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082P06.l.hi = N3.frac (277445945137) (2199023255552) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (277445945137 : Int) * 2199023255552 = (277445945137 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P06LogValue.hi) = q11EdgeS005G029082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082P06.a.lo = N3.frac (-577306313787) (549755813888) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-577306313787 : Int) * 549755813888 = (-577306313787 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082P06AtanValue.lo = q11EdgeS005G029082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082P06.a.hi = N3.frac (-288653156893) (274877906944) := by simp only [q11EdgeS005G029082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-288653156893 : Int) * 274877906944 = (-288653156893 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082P06AtanValue.hi = q11EdgeS005G029082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082P06_exact : edge (q11EdgeS005G029082X - pinnedEdge 6) q11EdgeS005G029082Y = q11EdgeS005G029082P06 := by
  rw [q11EdgeS005G029082P06U_exact]
  exact q11EdgeS005G029082P06AtU_exact

end Li2Lean.P0.Q11Data
end
