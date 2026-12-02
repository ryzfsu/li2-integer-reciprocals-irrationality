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

def q11EdgeS005G029082E2U : Rat := ((-3818193839042337239 : Rat) / 1924364635402445000)
def q11EdgeS005G029082E2LogArgument : Rat := ((15758110203065106719284433483806143121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082E2AtanArgument : Rat := ((-3818193839042337239 : Rat) / 1086050648250000000)
theorem q11EdgeS005G029082E2U_exact : q11EdgeS005G029082X - 2 = q11EdgeS005G029082E2U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 1 - (2 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (-3818193839042337239 : Int) * 1924364635402445000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - (2 : Rat)) = N3.frac (-3818193839042337239) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082E2U = N3.frac (-3818193839042337239) (1924364635402445000) := by simp only [q11EdgeS005G029082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3818193839042337239 : Int) * 1924364635402445000 = (-3818193839042337239 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - (2 : Rat)) = q11EdgeS005G029082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082E2LogArgument_exact : q11EdgeS005G029082E2U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082E2LogArgument := by
  have hBridge1 : q11EdgeS005G029082E2U = N3.frac (-3818193839042337239) (1924364635402445000) := by simp only [q11EdgeS005G029082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3818193839042337239 : Int) * (-3818193839042337239 : Int) * (3703179249987585076227111978025000000 : Int) = (14578604192500861491221933483806143121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E2U * q11EdgeS005G029082E2U) = N3.frac (14578604192500861491221933483806143121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2U ^ 2) = (q11EdgeS005G029082E2U * q11EdgeS005G029082E2U) := pow_two q11EdgeS005G029082E2U
  have hBridge8 : (q11EdgeS005G029082E2U ^ 2) = N3.frac (14578604192500861491221933483806143121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14578604192500861491221933483806143121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (15758110203065106719284433483806143121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082E2U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (15758110203065106719284433483806143121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082E2LogArgument = N3.frac (15758110203065106719284433483806143121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15758110203065106719284433483806143121 : Int) * 3703179249987585076227111978025000000 = (15758110203065106719284433483806143121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082E2U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082E2AtanArgument_exact : q11EdgeS005G029082E2U / q11EdgeS005G029082Y = q11EdgeS005G029082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G029082E2U = N3.frac (-3818193839042337239) (1924364635402445000) := by simp only [q11EdgeS005G029082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3818193839042337239 : Int) * 384872927080489 * (1086050648250000000 : Int) = (-3818193839042337239 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E2U / q11EdgeS005G029082Y) = N3.frac (-3818193839042337239) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082E2AtanArgument = N3.frac (-3818193839042337239) (1086050648250000000) := by simp only [q11EdgeS005G029082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3818193839042337239 : Int) * 1086050648250000000 = (-3818193839042337239 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082E2U / q11EdgeS005G029082Y) = q11EdgeS005G029082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082E2LogK : Int := 2
def q11EdgeS005G029082E2LogDown : Rat := ((584842922473 : Rat) / 549755813888)
def q11EdgeS005G029082E2LogUp : Rat := ((1169685844947 : Rat) / 1099511627776)
def q11EdgeS005G029082E2LogY : Rat := ((35087108585 : Rat) / 1134598736361)
theorem q11EdgeS005G029082E2LogK_exact : logRed q11EdgeS005G029082E2LogArgument = q11EdgeS005G029082E2LogK := by
  have hBridge1 : q11EdgeS005G029082E2LogArgument = N3.frac (15758110203065106719284433483806143121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1005641853596989437638781890782976719 : Int) * 15758110203065106719284433483806143121 + (4279300051124760631864570802688094277 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082E2LogArgument.num = (15758110203065106719284433483806143121 : Int) ∧ q11EdgeS005G029082E2LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (-1005641853596989437638781890782976719) (4279300051124760631864570802688094277) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 15758110203065106719284433483806143121 := by decide +kernel
  have hInt6 : (15758110203065106719284433483806143121 : Nat) < 2 ^ (123 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 15758110203065106719284433483806143121 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14812716999950340304908447912100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15758110203065106719284433483806143121 : Int) * 1 * (14812716999950340304908447912100000000 : Int) = (15758110203065106719284433483806143121 : Int) * 3703179249987585076227111978025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082E2LogArgument / pow2z (2 : Int)) = N3.frac (15758110203065106719284433483806143121) (14812716999950340304908447912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14812716999950340304908447912100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (15758110203065106719284433483806143121 : Int) * 3 ≤ (4 : Int) * 14812716999950340304908447912100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (14812716999950340304908447912100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 14812716999950340304908447912100000000 ≤ (15758110203065106719284433483806143121 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 121 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15758110203065106719284433483806143121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G029082E2LogDown_exact : rdn (q11EdgeS005G029082E2LogArgument / pow2z q11EdgeS005G029082E2LogK) = q11EdgeS005G029082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G029082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G029082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E2LogArgument = N3.frac (15758110203065106719284433483806143121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14812716999950340304908447912100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15758110203065106719284433483806143121 : Int) * 1 * (14812716999950340304908447912100000000 : Int) = (15758110203065106719284433483806143121 : Int) * 3703179249987585076227111978025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E2LogArgument / pow2z q11EdgeS005G029082E2LogK) = N3.frac (15758110203065106719284433483806143121) (14812716999950340304908447912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14812716999950340304908447912100000000 : Nat) := by decide +kernel
  have hInt17 : (1169685844946 : Int) * 14812716999950340304908447912100000000 ≤ (15758110203065106719284433483806143121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15758110203065106719284433483806143121 : Int) * 1099511627776 < ((1169685844946 : Int)+1) * 14812716999950340304908447912100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082E2LogArgument / pow2z q11EdgeS005G029082E2LogK)) = N3.frac (1169685844946) 1099511627776 := root129_rdn_cert (1169685844946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082E2LogDown = N3.frac (584842922473) (549755813888) := by simp only [q11EdgeS005G029082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1169685844946 : Int) * 549755813888 = (584842922473 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082E2LogArgument / pow2z q11EdgeS005G029082E2LogK)) = q11EdgeS005G029082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082E2LogUp_exact : rup (q11EdgeS005G029082E2LogArgument / pow2z q11EdgeS005G029082E2LogK) = q11EdgeS005G029082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G029082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G029082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E2LogArgument = N3.frac (15758110203065106719284433483806143121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14812716999950340304908447912100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15758110203065106719284433483806143121 : Int) * 1 * (14812716999950340304908447912100000000 : Int) = (15758110203065106719284433483806143121 : Int) * 3703179249987585076227111978025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E2LogArgument / pow2z q11EdgeS005G029082E2LogK) = N3.frac (15758110203065106719284433483806143121) (14812716999950340304908447912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14812716999950340304908447912100000000 : Nat) := by decide +kernel
  have hInt17 : ((1169685844947 : Int)-1) * 14812716999950340304908447912100000000 < (15758110203065106719284433483806143121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15758110203065106719284433483806143121 : Int) * 1099511627776 ≤ (1169685844947 : Int) * 14812716999950340304908447912100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082E2LogArgument / pow2z q11EdgeS005G029082E2LogK)) = N3.frac (1169685844947) 1099511627776 := root129_rup_cert (1169685844947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082E2LogUp = N3.frac (1169685844947) (1099511627776) := by simp only [q11EdgeS005G029082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1169685844947 : Int) * 1099511627776 = (1169685844947 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082E2LogArgument / pow2z q11EdgeS005G029082E2LogK)) = q11EdgeS005G029082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082E2LogY_exact : logCoordinate q11EdgeS005G029082E2LogDown = q11EdgeS005G029082E2LogY := by
  have hBridge1 : q11EdgeS005G029082E2LogDown = N3.frac (584842922473) (549755813888) := by simp only [q11EdgeS005G029082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((584842922473 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35087108585 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082E2LogDown - (1 : Rat)) = N3.frac (35087108585) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((584842922473 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1134598736361 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082E2LogDown + (1 : Rat)) = N3.frac (1134598736361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35087108585 : Int) * 549755813888 * (1134598736361 : Int) = (35087108585 : Int) * 549755813888 * (1134598736361 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082E2LogDown - (1 : Rat)) / (q11EdgeS005G029082E2LogDown + (1 : Rat))) = N3.frac (35087108585) (1134598736361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082E2LogDown = ((q11EdgeS005G029082E2LogDown - (1 : Rat)) / (q11EdgeS005G029082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082E2LogDown = N3.frac (35087108585) (1134598736361) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35087108585 : Int) * 1134598736361 = (35087108585 : Int) * 1134598736361 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082E2LogDown = q11EdgeS005G029082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082E2LogH0 : Rat := ((90767615624539717001513753626807577413718096873472513895438358066579848018908043467011522508746503413847452681514178093684 : Rat) / 90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759)
def q11EdgeS005G029082E2LogH1 : Rat := ((23509093202741429868636397897042194428885150018258836018963844010002331339096056160538388144391173 : Rat) / 70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479)
def q11EdgeS005G029082E2LogH2 : Rat := ((54792362754656903193024110702042072372860143258996164978690538702746235424 : Rat) / 273774659843295763884119758083343453438271267267621229166431905554189543995)
def q11EdgeS005G029082E2LogH3 : Rat := ((6080842861615356489238571766761078057788559181917 : Rat) / 42534237587087388666111494134865346283674234160719)
def q11EdgeS005G029082E2LogH4 : Rat := ((524871746843387335002428 : Rat) / 4720152406023919272915177)
def q11EdgeS005G029082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082E2LogP1 : Rat := ((1231105188855580702225 : Rat) / 1287314292551977983522321)
def q11EdgeS005G029082E2LogP2 : Rat := ((1515619986027135027255779624619824119950625 : Rat) / 1657178087808599558419928342916831673389905227041)
def q11EdgeS005G029082E2LogP3 : Rat := ((1865887629131228652782452573378552447640824760545848369827640625 : Rat) / 2133309037739966991304829283766312624194321563124321266231936926396282161)
def q11EdgeS005G029082E2LogP4 : Rat := ((2297103942044892975259764975874938079109697967213381033162135461802566768152437890625 : Rat) / 2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681)
def q11EdgeS005G029082E2LogP5 : Rat := ((2827976582392076874565637543708050378218243294052515282542784582953271650678474201799525638806635244140625 : Rat) / 3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601)
def q11EdgeS005G029082E2LogP6 : Rat := ((3481536644544957480611450329203608989490399388535902550619056123505689007813657233008228805141047282607242732233770254150390625 : Rat) / 4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921)
theorem q11EdgeS005G029082E2LogH6_exact : hsum (q11EdgeS005G029082E2LogY ^ 2) 6 0 = q11EdgeS005G029082E2LogH6 := by
  have hBridge1 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge8 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082E2LogH5_exact : hsum (q11EdgeS005G029082E2LogY ^ 2) 5 1 = q11EdgeS005G029082E2LogH5 := by
  have hBridge1 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge8 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1231105188855580702225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1287314292551977983522321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH6)) = q11EdgeS005G029082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 5 0 q11EdgeS005G029082E2LogH6 q11EdgeS005G029082E2LogH5 q11EdgeS005G029082E2LogH6_exact hBridge32
theorem q11EdgeS005G029082E2LogH4_exact : hsum (q11EdgeS005G029082E2LogY ^ 2) 4 2 = q11EdgeS005G029082E2LogH4 := by
  have hBridge1 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge8 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E2LogH4 = N3.frac (524871746843387335002428) (4720152406023919272915177) := by simp only [q11EdgeS005G029082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14160457218071757818745531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1231105188855580702225 : Int) * (1 : Int) * (14160457218071757818745531 : Int) = (1231105188855580702225 : Int) * 1287314292551977983522321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH5) = N3.frac (1231105188855580702225) (14160457218071757818745531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14160457218071757818745531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4720152406023919272915177 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14160457218071757818745531 + (1231105188855580702225 : Int) * 9) * (4720152406023919272915177 : Int) = (524871746843387335002428 : Int) * 9 * 14160457218071757818745531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH5)) = N3.frac (524871746843387335002428) (4720152406023919272915177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4720152406023919272915177 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4720152406023919272915177 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (524871746843387335002428 : Int) * 4720152406023919272915177 = (524871746843387335002428 : Int) * 4720152406023919272915177 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH5)) = q11EdgeS005G029082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 4 1 q11EdgeS005G029082E2LogH5 q11EdgeS005G029082E2LogH4 q11EdgeS005G029082E2LogH5_exact hBridge32
theorem q11EdgeS005G029082E2LogH3_exact : hsum (q11EdgeS005G029082E2LogY ^ 2) 3 3 = q11EdgeS005G029082E2LogH3 := by
  have hBridge1 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge8 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E2LogH3 = N3.frac (6080842861615356489238571766761078057788559181917) (42534237587087388666111494134865346283674234160719) := by simp only [q11EdgeS005G029082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E2LogH4 = N3.frac (524871746843387335002428) (4720152406023919272915177) := by simp only [q11EdgeS005G029082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4720152406023919272915177 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6076319655298198380873070590695049469096319165817 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1231105188855580702225 : Int) * (524871746843387335002428 : Int) * (6076319655298198380873070590695049469096319165817 : Int) = (646172331022586909357310866575512670320002300 : Int) * 1287314292551977983522321 * 4720152406023919272915177 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH4) = N3.frac (646172331022586909357310866575512670320002300) (6076319655298198380873070590695049469096319165817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6076319655298198380873070590695049469096319165817 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42534237587087388666111494134865346283674234160719 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6076319655298198380873070590695049469096319165817 + (646172331022586909357310866575512670320002300 : Int) * 7) * (42534237587087388666111494134865346283674234160719 : Int) = (6080842861615356489238571766761078057788559181917 : Int) * 7 * 6076319655298198380873070590695049469096319165817 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH4)) = N3.frac (6080842861615356489238571766761078057788559181917) (42534237587087388666111494134865346283674234160719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42534237587087388666111494134865346283674234160719 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42534237587087388666111494134865346283674234160719 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6080842861615356489238571766761078057788559181917 : Int) * 42534237587087388666111494134865346283674234160719 = (6080842861615356489238571766761078057788559181917 : Int) * 42534237587087388666111494134865346283674234160719 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH4)) = q11EdgeS005G029082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 3 2 q11EdgeS005G029082E2LogH4 q11EdgeS005G029082E2LogH3 q11EdgeS005G029082E2LogH4_exact hBridge32
theorem q11EdgeS005G029082E2LogH2_exact : hsum (q11EdgeS005G029082E2LogY ^ 2) 2 4 = q11EdgeS005G029082E2LogH2 := by
  have hBridge1 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge8 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E2LogH2 = N3.frac (54792362754656903193024110702042072372860143258996164978690538702746235424) (273774659843295763884119758083343453438271267267621229166431905554189543995) := by simp only [q11EdgeS005G029082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E2LogH3 = N3.frac (6080842861615356489238571766761078057788559181917) (42534237587087388666111494134865346283674234160719) := by simp only [q11EdgeS005G029082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42534237587087388666111494134865346283674234160719 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54754931968659152776823951616668690687654253453524245833286381110837908799 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1231105188855580702225 : Int) * (6080842861615356489238571766761078057788559181917 : Int) * (54754931968659152776823951616668690687654253453524245833286381110837908799 : Int) = (7486157199550083240031817074676337041177961094383829080831518381665325 : Int) * 1287314292551977983522321 * 42534237587087388666111494134865346283674234160719 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH3) = N3.frac (7486157199550083240031817074676337041177961094383829080831518381665325) (54754931968659152776823951616668690687654253453524245833286381110837908799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54754931968659152776823951616668690687654253453524245833286381110837908799 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (273774659843295763884119758083343453438271267267621229166431905554189543995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54754931968659152776823951616668690687654253453524245833286381110837908799 + (7486157199550083240031817074676337041177961094383829080831518381665325 : Int) * 5) * (273774659843295763884119758083343453438271267267621229166431905554189543995 : Int) = (54792362754656903193024110702042072372860143258996164978690538702746235424 : Int) * 5 * 54754931968659152776823951616668690687654253453524245833286381110837908799 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH3)) = N3.frac (54792362754656903193024110702042072372860143258996164978690538702746235424) (273774659843295763884119758083343453438271267267621229166431905554189543995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (273774659843295763884119758083343453438271267267621229166431905554189543995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (273774659843295763884119758083343453438271267267621229166431905554189543995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54792362754656903193024110702042072372860143258996164978690538702746235424 : Int) * 273774659843295763884119758083343453438271267267621229166431905554189543995 = (54792362754656903193024110702042072372860143258996164978690538702746235424 : Int) * 273774659843295763884119758083343453438271267267621229166431905554189543995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH3)) = q11EdgeS005G029082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 2 3 q11EdgeS005G029082E2LogH3 q11EdgeS005G029082E2LogH2 q11EdgeS005G029082E2LogH3_exact hBridge32
theorem q11EdgeS005G029082E2LogH1_exact : hsum (q11EdgeS005G029082E2LogY ^ 2) 1 5 = q11EdgeS005G029082E2LogH1 := by
  have hBridge1 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge8 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E2LogH1 = N3.frac (23509093202741429868636397897042194428885150018258836018963844010002331339096056160538388144391173) (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479) := by simp only [q11EdgeS005G029082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E2LogH2 = N3.frac (54792362754656903193024110702042072372860143258996164978690538702746235424) (273774659843295763884119758083343453438271267267621229166431905554189543995) := by simp only [q11EdgeS005G029082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (273774659843295763884119758083343453438271267267621229166431905554189543995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1231105188855580702225 : Int) * (54792362754656903193024110702042072372860143258996164978690538702746235424 : Int) * (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 : Int) = (13491032419383074576628407343440346169661777357367871955723174104903136708442988870408218123680 : Int) * 1287314292551977983522321 * 273774659843295763884119758083343453438271267267621229166431905554189543995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH2) = N3.frac (13491032419383074576628407343440346169661777357367871955723174104903136708442988870408218123680) (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 + (13491032419383074576628407343440346169661777357367871955723174104903136708442988870408218123680 : Int) * 3) * (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 : Int) = (23509093202741429868636397897042194428885150018258836018963844010002331339096056160538388144391173 : Int) * 3 * 70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH2)) = N3.frac (23509093202741429868636397897042194428885150018258836018963844010002331339096056160538388144391173) (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23509093202741429868636397897042194428885150018258836018963844010002331339096056160538388144391173 : Int) * 70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 = (23509093202741429868636397897042194428885150018258836018963844010002331339096056160538388144391173 : Int) * 70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH2)) = q11EdgeS005G029082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 1 4 q11EdgeS005G029082E2LogH2 q11EdgeS005G029082E2LogH1 q11EdgeS005G029082E2LogH2_exact hBridge32
theorem q11EdgeS005G029082E2LogH0_exact : hsum (q11EdgeS005G029082E2LogY ^ 2) 0 6 = q11EdgeS005G029082E2LogH0 := by
  have hBridge1 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge8 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E2LogH0 = N3.frac (90767615624539717001513753626807577413718096873472513895438358066579848018908043467011522508746503413847452681514178093684) (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759) := by simp only [q11EdgeS005G029082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E2LogH1 = N3.frac (23509093202741429868636397897042194428885150018258836018963844010002331339096056160538388144391173) (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479) := by simp only [q11EdgeS005G029082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1231105188855580702225 : Int) * (23509093202741429868636397897042194428885150018258836018963844010002331339096056160538388144391173 : Int) * (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 : Int) = (28942166627184436604890914798789454232251079203557287226284021238052803078619296540569098844279137644353338490431459925 : Int) * 1287314292551977983522321 * 70486806510966140382179308469096262248146464722704404441024362507692284607162839515003939778802479 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH1) = N3.frac (28942166627184436604890914798789454232251079203557287226284021238052803078619296540569098844279137644353338490431459925) (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 + (28942166627184436604890914798789454232251079203557287226284021238052803078619296540569098844279137644353338490431459925 : Int) * 1) * (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 : Int) = (90767615624539717001513753626807577413718096873472513895438358066579848018908043467011522508746503413847452681514178093684 : Int) * 1 * 90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH1)) = N3.frac (90767615624539717001513753626807577413718096873472513895438358066579848018908043467011522508746503413847452681514178093684) (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (90767615624539717001513753626807577413718096873472513895438358066579848018908043467011522508746503413847452681514178093684 : Int) * 90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 = (90767615624539717001513753626807577413718096873472513895438358066579848018908043467011522508746503413847452681514178093684 : Int) * 90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082E2LogY ^ 2) * q11EdgeS005G029082E2LogH1)) = q11EdgeS005G029082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 0 5 q11EdgeS005G029082E2LogH1 q11EdgeS005G029082E2LogH0 q11EdgeS005G029082E2LogH1_exact hBridge32
theorem q11EdgeS005G029082E2LogP0_exact : (q11EdgeS005G029082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082E2LogP0 := by
  have hBridge1 : q11EdgeS005G029082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082E2LogP1_exact : (q11EdgeS005G029082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082E2LogP1 := by
  have hBridge1 : q11EdgeS005G029082E2LogP1 = N3.frac (1231105188855580702225) (1287314292551977983522321) := by simp only [q11EdgeS005G029082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge10 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1231105188855580702225 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1 * 1287314292551977983522321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E2LogP0 * (q11EdgeS005G029082E2LogY ^ 2)) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1231105188855580702225 : Int) * 1287314292551977983522321 = (1231105188855580702225 : Int) * 1287314292551977983522321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E2LogP0 * (q11EdgeS005G029082E2LogY ^ 2)) = q11EdgeS005G029082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 0 q11EdgeS005G029082E2LogP0 q11EdgeS005G029082E2LogP1 q11EdgeS005G029082E2LogP0_exact hBridge19
theorem q11EdgeS005G029082E2LogP2_exact : (q11EdgeS005G029082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082E2LogP2 := by
  have hBridge1 : q11EdgeS005G029082E2LogP2 = N3.frac (1515619986027135027255779624619824119950625) (1657178087808599558419928342916831673389905227041) := by simp only [q11EdgeS005G029082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E2LogP1 = N3.frac (1231105188855580702225) (1287314292551977983522321) := by simp only [q11EdgeS005G029082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge10 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge9.trans hBridge8
  have hInt11 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1657178087808599558419928342916831673389905227041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1231105188855580702225 : Int) * (1231105188855580702225 : Int) * (1657178087808599558419928342916831673389905227041 : Int) = (1515619986027135027255779624619824119950625 : Int) * 1287314292551977983522321 * 1287314292551977983522321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E2LogP1 * (q11EdgeS005G029082E2LogY ^ 2)) = N3.frac (1515619986027135027255779624619824119950625) (1657178087808599558419928342916831673389905227041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1657178087808599558419928342916831673389905227041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1657178087808599558419928342916831673389905227041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1515619986027135027255779624619824119950625 : Int) * 1657178087808599558419928342916831673389905227041 = (1515619986027135027255779624619824119950625 : Int) * 1657178087808599558419928342916831673389905227041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E2LogP1 * (q11EdgeS005G029082E2LogY ^ 2)) = q11EdgeS005G029082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 1 q11EdgeS005G029082E2LogP1 q11EdgeS005G029082E2LogP2 q11EdgeS005G029082E2LogP1_exact hBridge19
theorem q11EdgeS005G029082E2LogP3_exact : (q11EdgeS005G029082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082E2LogP3 := by
  have hBridge1 : q11EdgeS005G029082E2LogP3 = N3.frac (1865887629131228652782452573378552447640824760545848369827640625) (2133309037739966991304829283766312624194321563124321266231936926396282161) := by simp only [q11EdgeS005G029082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E2LogP2 = N3.frac (1515619986027135027255779624619824119950625) (1657178087808599558419928342916831673389905227041) := by simp only [q11EdgeS005G029082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge10 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge9.trans hBridge8
  have hInt11 : (1657178087808599558419928342916831673389905227041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2133309037739966991304829283766312624194321563124321266231936926396282161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1515619986027135027255779624619824119950625 : Int) * (1231105188855580702225 : Int) * (2133309037739966991304829283766312624194321563124321266231936926396282161 : Int) = (1865887629131228652782452573378552447640824760545848369827640625 : Int) * 1657178087808599558419928342916831673389905227041 * 1287314292551977983522321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E2LogP2 * (q11EdgeS005G029082E2LogY ^ 2)) = N3.frac (1865887629131228652782452573378552447640824760545848369827640625) (2133309037739966991304829283766312624194321563124321266231936926396282161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2133309037739966991304829283766312624194321563124321266231936926396282161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2133309037739966991304829283766312624194321563124321266231936926396282161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1865887629131228652782452573378552447640824760545848369827640625 : Int) * 2133309037739966991304829283766312624194321563124321266231936926396282161 = (1865887629131228652782452573378552447640824760545848369827640625 : Int) * 2133309037739966991304829283766312624194321563124321266231936926396282161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E2LogP2 * (q11EdgeS005G029082E2LogY ^ 2)) = q11EdgeS005G029082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 2 q11EdgeS005G029082E2LogP2 q11EdgeS005G029082E2LogP3 q11EdgeS005G029082E2LogP2_exact hBridge19
theorem q11EdgeS005G029082E2LogP4_exact : (q11EdgeS005G029082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082E2LogP4 := by
  have hBridge1 : q11EdgeS005G029082E2LogP4 = N3.frac (2297103942044892975259764975874938079109697967213381033162135461802566768152437890625) (2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681) := by simp only [q11EdgeS005G029082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E2LogP3 = N3.frac (1865887629131228652782452573378552447640824760545848369827640625) (2133309037739966991304829283766312624194321563124321266231936926396282161) := by simp only [q11EdgeS005G029082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge10 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge9.trans hBridge8
  have hInt11 : (2133309037739966991304829283766312624194321563124321266231936926396282161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1865887629131228652782452573378552447640824760545848369827640625 : Int) * (1231105188855580702225 : Int) * (2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681 : Int) = (2297103942044892975259764975874938079109697967213381033162135461802566768152437890625 : Int) * 2133309037739966991304829283766312624194321563124321266231936926396282161 * 1287314292551977983522321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E2LogP3 * (q11EdgeS005G029082E2LogY ^ 2)) = N3.frac (2297103942044892975259764975874938079109697967213381033162135461802566768152437890625) (2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2297103942044892975259764975874938079109697967213381033162135461802566768152437890625 : Int) * 2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681 = (2297103942044892975259764975874938079109697967213381033162135461802566768152437890625 : Int) * 2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E2LogP3 * (q11EdgeS005G029082E2LogY ^ 2)) = q11EdgeS005G029082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 3 q11EdgeS005G029082E2LogP3 q11EdgeS005G029082E2LogP4 q11EdgeS005G029082E2LogP3_exact hBridge19
theorem q11EdgeS005G029082E2LogP5_exact : (q11EdgeS005G029082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082E2LogP5 := by
  have hBridge1 : q11EdgeS005G029082E2LogP5 = N3.frac (2827976582392076874565637543708050378218243294052515282542784582953271650678474201799525638806635244140625) (3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601) := by simp only [q11EdgeS005G029082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E2LogP4 = N3.frac (2297103942044892975259764975874938079109697967213381033162135461802566768152437890625) (2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681) := by simp only [q11EdgeS005G029082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge10 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge9.trans hBridge8
  have hInt11 : (2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2297103942044892975259764975874938079109697967213381033162135461802566768152437890625 : Int) * (1231105188855580702225 : Int) * (3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601 : Int) = (2827976582392076874565637543708050378218243294052515282542784582953271650678474201799525638806635244140625 : Int) * 2746239214712966508396596433860893334343368755430041731468481656143855244434915825259893757615681 * 1287314292551977983522321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E2LogP4 * (q11EdgeS005G029082E2LogY ^ 2)) = N3.frac (2827976582392076874565637543708050378218243294052515282542784582953271650678474201799525638806635244140625) (3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2827976582392076874565637543708050378218243294052515282542784582953271650678474201799525638806635244140625 : Int) * 3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601 = (2827976582392076874565637543708050378218243294052515282542784582953271650678474201799525638806635244140625 : Int) * 3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E2LogP4 * (q11EdgeS005G029082E2LogY ^ 2)) = q11EdgeS005G029082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 4 q11EdgeS005G029082E2LogP4 q11EdgeS005G029082E2LogP5 q11EdgeS005G029082E2LogP4_exact hBridge19
theorem q11EdgeS005G029082E2LogP6_exact : (q11EdgeS005G029082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082E2LogP6 := by
  have hBridge1 : q11EdgeS005G029082E2LogP6 = N3.frac (3481536644544957480611450329203608989490399388535902550619056123505689007813657233008228805141047282607242732233770254150390625) (4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921) := by simp only [q11EdgeS005G029082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E2LogP5 = N3.frac (2827976582392076874565637543708050378218243294052515282542784582953271650678474201799525638806635244140625) (3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601) := by simp only [q11EdgeS005G029082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge10 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge9.trans hBridge8
  have hInt11 : (3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2827976582392076874565637543708050378218243294052515282542784582953271650678474201799525638806635244140625 : Int) * (1231105188855580702225 : Int) * (4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921 : Int) = (3481536644544957480611450329203608989490399388535902550619056123505689007813657233008228805141047282607242732233770254150390625 : Int) * 3535272991866722047983462183584757972447500485490998309410860027740589423993354188459907275710476270501419454923003115601 * 1287314292551977983522321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E2LogP5 * (q11EdgeS005G029082E2LogY ^ 2)) = N3.frac (3481536644544957480611450329203608989490399388535902550619056123505689007813657233008228805141047282607242732233770254150390625) (4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3481536644544957480611450329203608989490399388535902550619056123505689007813657233008228805141047282607242732233770254150390625 : Int) * 4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921 = (3481536644544957480611450329203608989490399388535902550619056123505689007813657233008228805141047282607242732233770254150390625 : Int) * 4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E2LogP5 * (q11EdgeS005G029082E2LogY ^ 2)) = q11EdgeS005G029082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2LogY ^ 2) 5 q11EdgeS005G029082E2LogP5 q11EdgeS005G029082E2LogP6 q11EdgeS005G029082E2LogP5_exact hBridge19
def q11EdgeS005G029082E2LogPositive : QI := ⟨((398068140471 : Rat) / 274877906944), ((796136280943 : Rat) / 549755813888)⟩
theorem q11EdgeS005G029082E2LogPositive_exact : logPos q11EdgeS005G029082E2LogArgument q11EdgeS005G029082E2LogK = q11EdgeS005G029082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082E2LogArgument q11EdgeS005G029082E2LogK q11EdgeS005G029082E2LogDown q11EdgeS005G029082E2LogUp q11EdgeS005G029082E2LogY q11EdgeS005G029082E2LogH0 q11EdgeS005G029082E2LogP6 q11EdgeS005G029082E2LogPositive
    q11EdgeS005G029082E2LogDown_exact q11EdgeS005G029082E2LogUp_exact q11EdgeS005G029082E2LogY_exact q11EdgeS005G029082E2LogH0_exact q11EdgeS005G029082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E2LogDown = N3.frac (584842922473) (549755813888) := by simp only [q11EdgeS005G029082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082E2LogUp = N3.frac (1169685844947) (1099511627776) := by simp only [q11EdgeS005G029082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082E2LogY = N3.frac (35087108585) (1134598736361) := by simp only [q11EdgeS005G029082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082E2LogH0 = N3.frac (90767615624539717001513753626807577413718096873472513895438358066579848018908043467011522508746503413847452681514178093684) (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759) := by simp only [q11EdgeS005G029082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082E2LogP6 = N3.frac (3481536644544957480611450329203608989490399388535902550619056123505689007813657233008228805141047282607242732233770254150390625) (4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921) := by simp only [q11EdgeS005G029082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (584842922473 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1134598736361 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1134598736361 ≤ (35087108585 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G029082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35087108585 : Int) * (90767615624539717001513753626807577413718096873472513895438358066579848018908043467011522508746503413847452681514178093684 : Int) * (102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 : Int) = (3184773185419767641077283682874735035615920333579079101062167005656197787012223654256933155710560177520738764861937388990118810677140 : Int) * 1134598736361 * 90738673457912532564908862712008787959485845794268956608212074045341795215829424170470953409902224276203099343023746633759 := by decide +kernel
  have hBridge21 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0) = N3.frac (3184773185419767641077283682874735035615920333579079101062167005656197787012223654256933155710560177520738764861937388990118810677140) (102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3184773185419767641077283682874735035615920333579079101062167005656197787012223654256933155710560177520738764861937388990118810677140 : Int) * (102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 : Int) = (6369546370839535282154567365749470071231840667158158202124334011312395574024447308513866311421120355041477529723874777980237621354280 : Int) * 1 * 102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) = N3.frac (6369546370839535282154567365749470071231840667158158202124334011312395574024447308513866311421120355041477529723874777980237621354280) (102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5163567302510227180747621094583561606010880731108501349003089710628394899331796485392862683899251874217852010423498392043215365076582613189531930102365457481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35087108585 : Int) * (3481536644544957480611450329203608989490399388535902550619056123505689007813657233008228805141047282607242732233770254150390625 : Int) * (5163567302510227180747621094583561606010880731108501349003089710628394899331796485392862683899251874217852010423498392043215365076582613189531930102365457481 : Int) = (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625 : Int) * 1134598736361 * 4551007450503023908812136613822545531569269961016416021352031126289137398388056977858975963897214804627596082526339255723626060658993723126829921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) = N3.frac (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625) (5163567302510227180747621094583561606010880731108501349003089710628394899331796485392862683899251874217852010423498392043215365076582613189531930102365457481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1134598736361 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (35087108585 : Int) * (35087108585 : Int) * (1287314292551977983522321 : Int) = (1231105188855580702225 : Int) * 1134598736361 * 1134598736361 := by decide +kernel
  have hBridge36 : (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) = N3.frac (1231105188855580702225) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G029082E2LogY ^ 2) = (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogY) := pow_two q11EdgeS005G029082E2LogY
  have hBridge38 : (q11EdgeS005G029082E2LogY ^ 2) = N3.frac (1231105188855580702225) (1287314292551977983522321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1287314292551977983522321 - (1231105188855580702225 : Int) * 1) * (1287314292551977983522321 : Int) = (1286083187363122402820096 : Int) * 1 * 1287314292551977983522321 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2)) = N3.frac (1286083187363122402820096) (1287314292551977983522321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5163567302510227180747621094583561606010880731108501349003089710628394899331796485392862683899251874217852010423498392043215365076582613189531930102365457481 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1287314292551977983522321 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5158629196458034272426491425597132089998413555314541810381754216344968306313060848852703004907071671700192091113878813576226581736939492944339235136136544256 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1286083187363122402820096 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625 : Int) * 1287314292551977983522321 * (5158629196458034272426491425597132089998413555314541810381754216344968306313060848852703004907071671700192091113878813576226581736939492944339235136136544256 : Int) = (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625 : Int) * 5163567302510227180747621094583561606010880731108501349003089710628394899331796485392862683899251874217852010423498392043215365076582613189531930102365457481 * (1286083187363122402820096 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))) = N3.frac (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625) (5158629196458034272426491425597132089998413555314541810381754216344968306313060848852703004907071671700192091113878813576226581736939492944339235136136544256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5158629196458034272426491425597132089998413555314541810381754216344968306313060848852703004907071671700192091113878813576226581736939492944339235136136544256 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2579314598229017136213245712798566044999206777657270905190877108172484153156530424426351502453535835850096045556939406788113290868469746472169617568068272128 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625 : Int) * (2579314598229017136213245712798566044999206777657270905190877108172484153156530424426351502453535835850096045556939406788113290868469746472169617568068272128 : Int) = (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625 : Int) * 1 * 5158629196458034272426491425597132089998413555314541810381754216344968306313060848852703004907071671700192091113878813576226581736939492944339235136136544256 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2)))) = N3.frac (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625) (2579314598229017136213245712798566044999206777657270905190877108172484153156530424426351502453535835850096045556939406788113290868469746472169617568068272128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G029082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G029082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G029082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G029082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1169685844947 : Int) * 549755813888 - (584842922473 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G029082E2LogUp - q11EdgeS005G029082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1169685844946 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (584842922473 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1169685844946 : Int) = (1 : Int) * 1099511627776 * (584842922473 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G029082E2LogUp - q11EdgeS005G029082E2LogDown) / q11EdgeS005G029082E2LogDown) = N3.frac (1) (1169685844946) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2579314598229017136213245712798566044999206777657270905190877108172484153156530424426351502453535835850096045556939406788113290868469746472169617568068272128 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((6369546370839535282154567365749470071231840667158158202124334011312395574024447308513866311421120355041477529723874777980237621354280 : Int) * 2579314598229017136213245712798566044999206777657270905190877108172484153156530424426351502453535835850096045556939406788113290868469746472169617568068272128 - (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625 : Int) * 102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999) * (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 : Int) = (12287649747999777567082253619348489045165339041031418295186285197954984589049903882978090196979628167732291341094533647145913088841609631643189584329421213195 : Int) * 102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 * 2579314598229017136213245712798566044999206777657270905190877108172484153156530424426351502453535835850096045556939406788113290868469746472169617568068272128 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))))) = N3.frac (12287649747999777567082253619348489045165339041031418295186285197954984589049903882978090196979628167732291341094533647145913088841609631643189584329421213195) (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G029082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((12287649747999777567082253619348489045165339041031418295186285197954984589049903882978090196979628167732291341094533647145913088841609631643189584329421213195 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856) * (94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 : Int) = (137145864746613828104898075158701704784088982806495545688170119823937071848895862068782878651379862175051103271324159419848749200254002731299103866468974406079754542015457927 : Int) * 198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))))) + ((q11EdgeS005G029082E2LogK : Rat) * L2.lo)) = N3.frac (137145864746613828104898075158701704784088982806495545688170119823937071848895862068782878651379862175051103271324159419848749200254002731299103866468974406079754542015457927) (94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2579314598229017136213245712798566044999206777657270905190877108172484153156530424426351502453535835850096045556939406788113290868469746472169617568068272128 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((6369546370839535282154567365749470071231840667158158202124334011312395574024447308513866311421120355041477529723874777980237621354280 : Int) * 2579314598229017136213245712798566044999206777657270905190877108172484153156530424426351502453535835850096045556939406788113290868469746472169617568068272128 + (122157054289805471036421989895101025188131767160576816964549281175653281082398704780530370284508732245459507653338376511317802779541015625 : Int) * 102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999) * (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 : Int) = (12287649747999777585894439979978531584774325484876976174158577340683814401590493184028695483669028703933968364908878412946677267455719614386131212378737619445 : Int) * 102951984244420969765010857844174802278759832301442864543447359767347766270219299928338614389129967728343254357586492211478788863410999 * 2579314598229017136213245712798566044999206777657270905190877108172484153156530424426351502453535835850096045556939406788113290868469746472169617568068272128 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))))) = N3.frac (12287649747999777585894439979978531584774325484876976174158577340683814401590493184028695483669028703933968364908878412946677267455719614386131212378737619445) (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1169685844946 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((12287649747999777585894439979978531584774325484876976174158577340683814401590493184028695483669028703933968364908878412946677267455719614386131212378737619445 : Int) * 1169685844946 + (1 : Int) * 198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856) * (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 : Int) = (12287649748169572941563468588847904937552169647396479440145063683145253524009042236747765099774076829021431364954997973802245961294949098149090285036026081781 : Int) * 198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 * 1169685844946 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))))) + ((q11EdgeS005G029082E2LogUp - q11EdgeS005G029082E2LogDown) / q11EdgeS005G029082E2LogDown)) = N3.frac (12287649748169572941563468588847904937552169647396479440145063683145253524009042236747765099774076829021431364954997973802245961294949098149090285036026081781) (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G029082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((12287649748169572941563468588847904937552169647396479440145063683145253524009042236747765099774076829021431364954997973802245961294949098149090285036026081781 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856) * (94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 : Int) = (137145864746694792848931139723228589116442417581912892793143272141436942461211294344759172912540023358718666783763080797687478898182006106901478013645883475876657256318227833 : Int) * 198607224063634319488419919885489585464938921879609859699697537329281279793052842680829065688922259360457395507884334322684723396872170478357060552741256953856 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))))) + ((q11EdgeS005G029082E2LogUp - q11EdgeS005G029082E2LogDown) / q11EdgeS005G029082E2LogDown)) + ((q11EdgeS005G029082E2LogK : Rat) * L2.hi)) = N3.frac (137145864746694792848931139723228589116442417581912892793143272141436942461211294344759172912540023358718666783763080797687478898182006106901478013645883475876657256318227833) (94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1592272561884 : Int) * 94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 ≤ (137145864746613828104898075158701704784088982806495545688170119823937071848895862068782878651379862175051103271324159419848749200254002731299103866468974406079754542015457927 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (137145864746613828104898075158701704784088982806495545688170119823937071848895862068782878651379862175051103271324159419848749200254002731299103866468974406079754542015457927 : Int) * 1099511627776 < ((1592272561884 : Int)+1) * 94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))))) + ((q11EdgeS005G029082E2LogK : Rat) * L2.lo))) = N3.frac (1592272561884) 1099511627776 := root129_rdn_cert (1592272561884 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1592272561886 : Int)-1) * 94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 < (137145864746694792848931139723228589116442417581912892793143272141436942461211294344759172912540023358718666783763080797687478898182006106901478013645883475876657256318227833 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (137145864746694792848931139723228589116442417581912892793143272141436942461211294344759172912540023358718666783763080797687478898182006106901478013645883475876657256318227833 : Int) * 1099511627776 ≤ (1592272561886 : Int) * 94703304321114692444047889654869835598439656200222902154778259911194457909132405605711491436444406204441735986654441033689843843875966300180940891619328000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))))) + ((q11EdgeS005G029082E2LogUp - q11EdgeS005G029082E2LogDown) / q11EdgeS005G029082E2LogDown)) + ((q11EdgeS005G029082E2LogK : Rat) * L2.hi))) = N3.frac (1592272561886) 1099511627776 := root129_rup_cert (1592272561886 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G029082E2LogPositive.lo = N3.frac (398068140471) (274877906944) := by simp only [q11EdgeS005G029082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G029082E2LogPositive.hi = N3.frac (796136280943) (549755813888) := by simp only [q11EdgeS005G029082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1592272561884 : Int) * 274877906944 = (398068140471 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))))) + ((q11EdgeS005G029082E2LogK : Rat) * L2.lo))) = q11EdgeS005G029082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1592272561886 : Int) * 549755813888 = (796136280943 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E2LogY * q11EdgeS005G029082E2LogP6) / ((1 : Rat) - (q11EdgeS005G029082E2LogY ^ 2))))) + ((q11EdgeS005G029082E2LogUp - q11EdgeS005G029082E2LogDown) / q11EdgeS005G029082E2LogDown)) + ((q11EdgeS005G029082E2LogK : Rat) * L2.hi))) = q11EdgeS005G029082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G029082E2LogValue : QI := ⟨((398068140471 : Rat) / 274877906944), ((796136280943 : Rat) / 549755813888)⟩
theorem q11EdgeS005G029082E2LogValue_exact : logI q11EdgeS005G029082E2LogArgument = q11EdgeS005G029082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082E2LogArgument q11EdgeS005G029082E2LogK q11EdgeS005G029082E2LogPositive q11EdgeS005G029082E2LogValue q11EdgeS005G029082E2LogK_exact q11EdgeS005G029082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E2LogArgument = N3.frac (15758110203065106719284433483806143121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (15758110203065106719284433483806143121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082E2LogPositive.lo = N3.frac (398068140471) (274877906944) := by simp only [q11EdgeS005G029082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082E2LogPositive.hi = N3.frac (796136280943) (549755813888) := by simp only [q11EdgeS005G029082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082E2LogValue.lo = N3.frac (398068140471) (274877906944) := by simp only [q11EdgeS005G029082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082E2LogValue.hi = N3.frac (796136280943) (549755813888) := by simp only [q11EdgeS005G029082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (398068140471 : Int) * 274877906944 = (398068140471 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082E2LogPositive.lo = q11EdgeS005G029082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (796136280943 : Int) * 549755813888 = (796136280943 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082E2LogPositive.hi = q11EdgeS005G029082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082E2AtanMagnitude : Rat := ((3818193839042337239 : Rat) / 1086050648250000000)
def q11EdgeS005G029082E2AtanReduced : Rat := ((1086050648250000000 : Rat) / 3818193839042337239)
def q11EdgeS005G029082E2AtanRatio : Rat := ((526008753957662761 : Rat) / 16358826004419348956)
def q11EdgeS005G029082E2AtanDown : Rat := ((8838542893 : Rat) / 274877906944)
def q11EdgeS005G029082E2AtanUp : Rat := ((35354171573 : Rat) / 1099511627776)
def q11EdgeS005G029082E2AtanIndex : Nat := 1
theorem q11EdgeS005G029082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082E2AtanArgument = q11EdgeS005G029082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082E2AtanArgument = N3.frac (-3818193839042337239) (1086050648250000000) := by simp only [q11EdgeS005G029082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3818193839042337239 : Int) * 1 < (0 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082E2AtanArgument) = N3.frac (3818193839042337239) (1086050648250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3818193839042337239) (1086050648250000000))
  have hBridge8 : q11EdgeS005G029082E2AtanMagnitude = N3.frac (3818193839042337239) (1086050648250000000) := by simp only [q11EdgeS005G029082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3818193839042337239 : Int) * 1086050648250000000 = (3818193839042337239 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082E2AtanArgument) = q11EdgeS005G029082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082E2AtanMagnitude = q11EdgeS005G029082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G029082E2AtanMagnitude = N3.frac (3818193839042337239) (1086050648250000000) := by simp only [q11EdgeS005G029082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1086050648250000000 < (3818193839042337239 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1086050648250000000 * (3818193839042337239 : Int) = (1086050648250000000 : Int) * 1 * (3818193839042337239 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082E2AtanMagnitude) = N3.frac (1086050648250000000) (3818193839042337239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082E2AtanReduced = N3.frac (1086050648250000000) (3818193839042337239) := by simp only [q11EdgeS005G029082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1086050648250000000 : Int) * 3818193839042337239 = (1086050648250000000 : Int) * 3818193839042337239 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082E2AtanMagnitude) = q11EdgeS005G029082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082E2AtanIndex_exact : atIdx q11EdgeS005G029082E2AtanReduced = q11EdgeS005G029082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G029082E2AtanReduced = N3.frac (1086050648250000000) (3818193839042337239) := by simp only [q11EdgeS005G029082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3818193839042337239 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3818193839042337239 ≤ (1086050648250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3818193839042337239 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1086050648250000000 : Int) * 8 < (3 : Int) * 3818193839042337239 := by decide +kernel
  have hBridge25 : q11EdgeS005G029082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G029082E2AtanIndex]
theorem q11EdgeS005G029082E2AtanRatio_exact : (q11EdgeS005G029082E2AtanReduced - (q11EdgeS005G029082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082E2AtanReduced * ((q11EdgeS005G029082E2AtanIndex : Rat) / 4)) = q11EdgeS005G029082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G029082E2AtanReduced = N3.frac (1086050648250000000) (3818193839042337239) := by simp only [q11EdgeS005G029082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G029082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G029082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G029082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15272775356169348956 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1086050648250000000 : Int) * 4 - (1 : Int) * 3818193839042337239) * (15272775356169348956 : Int) = (526008753957662761 : Int) * 3818193839042337239 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082E2AtanReduced - ((q11EdgeS005G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (526008753957662761) (15272775356169348956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1086050648250000000 : Int) * (1 : Int) * (3818193839042337239 : Int) = (271512662062500000 : Int) * 3818193839042337239 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082E2AtanReduced * ((q11EdgeS005G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (271512662062500000) (3818193839042337239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3818193839042337239 + (271512662062500000 : Int) * 1) * (3818193839042337239 : Int) = (4089706501104837239 : Int) * 1 * 3818193839042337239 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082E2AtanReduced * ((q11EdgeS005G029082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4089706501104837239) (3818193839042337239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15272775356169348956 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3818193839042337239 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16358826004419348956 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4089706501104837239 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (526008753957662761 : Int) * 3818193839042337239 * (16358826004419348956 : Int) = (526008753957662761 : Int) * 15272775356169348956 * (4089706501104837239 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082E2AtanReduced - ((q11EdgeS005G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082E2AtanReduced * ((q11EdgeS005G029082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (526008753957662761) (16358826004419348956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082E2AtanRatio = N3.frac (526008753957662761) (16358826004419348956) := by simp only [q11EdgeS005G029082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (16358826004419348956 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (16358826004419348956 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (526008753957662761 : Int) * 16358826004419348956 = (526008753957662761 : Int) * 16358826004419348956 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082E2AtanReduced - ((q11EdgeS005G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082E2AtanReduced * ((q11EdgeS005G029082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082E2AtanDown_exact : rdn q11EdgeS005G029082E2AtanRatio = q11EdgeS005G029082E2AtanDown := by
  have hBridge1 : q11EdgeS005G029082E2AtanRatio = N3.frac (526008753957662761) (16358826004419348956) := by simp only [q11EdgeS005G029082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16358826004419348956 : Nat) := by decide +kernel
  have hInt3 : (35354171572 : Int) * 16358826004419348956 ≤ (526008753957662761 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (526008753957662761 : Int) * 1099511627776 < ((35354171572 : Int)+1) * 16358826004419348956 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082E2AtanRatio) = N3.frac (35354171572) 1099511627776 := root129_rdn_cert (35354171572 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35354171572 : Int) * 274877906944 = (8838542893 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082E2AtanRatio) = q11EdgeS005G029082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082E2AtanUp_exact : rup q11EdgeS005G029082E2AtanRatio = q11EdgeS005G029082E2AtanUp := by
  have hBridge1 : q11EdgeS005G029082E2AtanRatio = N3.frac (526008753957662761) (16358826004419348956) := by simp only [q11EdgeS005G029082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16358826004419348956 : Nat) := by decide +kernel
  have hInt3 : ((35354171573 : Int)-1) * 16358826004419348956 < (526008753957662761 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (526008753957662761 : Int) * 1099511627776 ≤ (35354171573 : Int) * 16358826004419348956 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082E2AtanRatio) = N3.frac (35354171573) 1099511627776 := root129_rup_cert (35354171573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082E2AtanUp = N3.frac (35354171573) (1099511627776) := by simp only [q11EdgeS005G029082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35354171573 : Int) * 1099511627776 = (35354171573 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082E2AtanRatio) = q11EdgeS005G029082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082E2AtanH0 : Rat := ((8530058013391633628029470806281825556742378824699320152119387559045162313657027328893453681609536878485020792196942573 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G029082E2AtanH1 : Rat := ((37621089563306380392136770375953564808389988573210348463149853478061570595809871072743156957083 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G029082E2AtanH2 : Rat := ((298711303224759958192290429437317083766431816063388671293662732356679453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G029082E2AtanH3 : Rat := ((564735973026188678650299287865482052516643093039 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G029082E2AtanH4 : Rat := ((830433422420814950325455 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G029082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082E2AtanP1 : Rat := ((78119840471400809449 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G029082E2AtanP2 : Rat := ((6102709475277111842271459469172407683601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G029082E2AtanP3 : Rat := ((476742690651954119258064226327903029216149588025738483145849 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G029082E2AtanP4 : Rat := ((37243062939637041756006273422320927789684356099908617963597419345102662524327201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G029082E2AtanP5 : Rat := ((2909422135510785376157484028793132956385796333337769147646639446623050275223323637740760205528522249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G029082E2AtanP6 : Rat := ((227283593090064821568384860522224856123957886045875996832972450232405856375161336170223140809344880035073153035405930801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G029082E2AtanH6_exact : hsum (-q11EdgeS005G029082E2AtanDown ^ 2) 6 0 = q11EdgeS005G029082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge8 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (-78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082E2AtanH5_exact : hsum (-q11EdgeS005G029082E2AtanDown ^ 2) 5 1 = q11EdgeS005G029082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge8 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (-78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-78119840471400809449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH6)) = q11EdgeS005G029082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E2AtanDown ^ 2) 5 0 q11EdgeS005G029082E2AtanH6 q11EdgeS005G029082E2AtanH5 q11EdgeS005G029082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0290ee6e7a33cdd7 : q11EdgeS005G029082E2AtanH4 = N3.frac (830433422420814950325455) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanH4_exact : hsum (-q11EdgeS005G029082E2AtanDown ^ 2) 4 2 = q11EdgeS005G029082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge8 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (-78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082E2AtanH4 = N3.frac (830433422420814950325455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0290ee6e7a33cdd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-78119840471400809449 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-78119840471400809449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH5) = N3.frac (-78119840471400809449) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-78119840471400809449 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830433422420814950325455 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH5)) = N3.frac (830433422420814950325455) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830433422420814950325455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830433422420814950325455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH5)) = q11EdgeS005G029082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E2AtanDown ^ 2) 4 1 q11EdgeS005G029082E2AtanH5 q11EdgeS005G029082E2AtanH4 q11EdgeS005G029082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_007ea2e6ce6d6a8c : q11EdgeS005G029082E2AtanH3 = N3.frac (564735973026188678650299287865482052516643093039) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanH3_exact : hsum (-q11EdgeS005G029082E2AtanDown ^ 2) 3 3 = q11EdgeS005G029082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge8 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (-78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082E2AtanH3 = N3.frac (564735973026188678650299287865482052516643093039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_007ea2e6ce6d6a8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E2AtanH4 = N3.frac (830433422420814950325455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0290ee6e7a33cdd7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-78119840471400809449 : Int) * (830433422420814950325455 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-64873326481633464111708005216860212989224295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH4) = N3.frac (-64873326481633464111708005216860212989224295) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-64873326481633464111708005216860212989224295 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564735973026188678650299287865482052516643093039 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH4)) = N3.frac (564735973026188678650299287865482052516643093039) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564735973026188678650299287865482052516643093039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564735973026188678650299287865482052516643093039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH4)) = q11EdgeS005G029082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E2AtanDown ^ 2) 3 2 q11EdgeS005G029082E2AtanH4 q11EdgeS005G029082E2AtanH3 q11EdgeS005G029082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5da437e2d9d7387d : q11EdgeS005G029082E2AtanH2 = N3.frac (298711303224759958192290429437317083766431816063388671293662732356679453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanH2_exact : hsum (-q11EdgeS005G029082E2AtanDown ^ 2) 2 4 = q11EdgeS005G029082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge8 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (-78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082E2AtanH2 = N3.frac (298711303224759958192290429437317083766431816063388671293662732356679453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5da437e2d9d7387d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E2AtanH3 = N3.frac (564735973026188678650299287865482052516643093039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_007ea2e6ce6d6a8c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-78119840471400809449 : Int) * (564735973026188678650299287865482052516643093039 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-44117084121267170195486769511316228571368258748239275362819617325511 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH3) = N3.frac (-44117084121267170195486769511316228571368258748239275362819617325511) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-44117084121267170195486769511316228571368258748239275362819617325511 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298711303224759958192290429437317083766431816063388671293662732356679453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH3)) = N3.frac (298711303224759958192290429437317083766431816063388671293662732356679453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298711303224759958192290429437317083766431816063388671293662732356679453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298711303224759958192290429437317083766431816063388671293662732356679453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH3)) = q11EdgeS005G029082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E2AtanDown ^ 2) 2 3 q11EdgeS005G029082E2AtanH3 q11EdgeS005G029082E2AtanH2 q11EdgeS005G029082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_549f4cdd29ad6573 : q11EdgeS005G029082E2AtanH1 = N3.frac (37621089563306380392136770375953564808389988573210348463149853478061570595809871072743156957083) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanH1_exact : hsum (-q11EdgeS005G029082E2AtanDown ^ 2) 1 5 = q11EdgeS005G029082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge8 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (-78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082E2AtanH1 = N3.frac (37621089563306380392136770375953564808389988573210348463149853478061570595809871072743156957083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_549f4cdd29ad6573
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E2AtanH2 = N3.frac (298711303224759958192290429437317083766431816063388671293662732356679453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5da437e2d9d7387d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-78119840471400809449 : Int) * (298711303224759958192290429437317083766431816063388671293662732356679453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-23335279354922482104105945851743607841147341736153448606022026007395823816591257526026551397 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH2) = N3.frac (-23335279354922482104105945851743607841147341736153448606022026007395823816591257526026551397) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-23335279354922482104105945851743607841147341736153448606022026007395823816591257526026551397 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37621089563306380392136770375953564808389988573210348463149853478061570595809871072743156957083 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH2)) = N3.frac (37621089563306380392136770375953564808389988573210348463149853478061570595809871072743156957083) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37621089563306380392136770375953564808389988573210348463149853478061570595809871072743156957083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37621089563306380392136770375953564808389988573210348463149853478061570595809871072743156957083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH2)) = q11EdgeS005G029082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E2AtanDown ^ 2) 1 4 q11EdgeS005G029082E2AtanH2 q11EdgeS005G029082E2AtanH1 q11EdgeS005G029082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1bcbfb3bfe94a644 : q11EdgeS005G029082E2AtanH0 = N3.frac (8530058013391633628029470806281825556742378824699320152119387559045162313657027328893453681609536878485020792196942573) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanH0_exact : hsum (-q11EdgeS005G029082E2AtanDown ^ 2) 0 6 = q11EdgeS005G029082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge8 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (-78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082E2AtanH0 = N3.frac (8530058013391633628029470806281825556742378824699320152119387559045162313657027328893453681609536878485020792196942573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1bcbfb3bfe94a644
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E2AtanH1 = N3.frac (37621089563306380392136770375953564808389988573210348463149853478061570595809871072743156957083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_549f4cdd29ad6573
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-78119840471400809449 : Int) * (37621089563306380392136770375953564808389988573210348463149853478061570595809871072743156957083 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-2938953515045776379708815405525807920202211060853141908164731311801807482837344140948354213977664977164581953877267 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH1) = N3.frac (-2938953515045776379708815405525807920202211060853141908164731311801807482837344140948354213977664977164581953877267) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-2938953515045776379708815405525807920202211060853141908164731311801807482837344140948354213977664977164581953877267 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8530058013391633628029470806281825556742378824699320152119387559045162313657027328893453681609536878485020792196942573 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH1)) = N3.frac (8530058013391633628029470806281825556742378824699320152119387559045162313657027328893453681609536878485020792196942573) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8530058013391633628029470806281825556742378824699320152119387559045162313657027328893453681609536878485020792196942573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8530058013391633628029470806281825556742378824699320152119387559045162313657027328893453681609536878485020792196942573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082E2AtanDown ^ 2)) * q11EdgeS005G029082E2AtanH1)) = q11EdgeS005G029082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E2AtanDown ^ 2) 0 5 q11EdgeS005G029082E2AtanH1 q11EdgeS005G029082E2AtanH0 q11EdgeS005G029082E2AtanH1_exact hBridge33
theorem q11EdgeS005G029082E2AtanP0_exact : (q11EdgeS005G029082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G029082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9a5d2bd9497fe8d : q11EdgeS005G029082E2AtanP1 = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanP1_exact : (q11EdgeS005G029082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G029082E2AtanP1 = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9a5d2bd9497fe8d
  have hBridge2 : q11EdgeS005G029082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge10 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (78119840471400809449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082E2AtanP0 * (q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78119840471400809449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (78119840471400809449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E2AtanP0 * (q11EdgeS005G029082E2AtanDown ^ 2)) = q11EdgeS005G029082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2AtanDown ^ 2) 0 q11EdgeS005G029082E2AtanP0 q11EdgeS005G029082E2AtanP1 q11EdgeS005G029082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f191fc2c22a02459 : q11EdgeS005G029082E2AtanP2 = N3.frac (6102709475277111842271459469172407683601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanP2_exact : (q11EdgeS005G029082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G029082E2AtanP2 = N3.frac (6102709475277111842271459469172407683601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f191fc2c22a02459
  have hBridge2 : q11EdgeS005G029082E2AtanP1 = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9a5d2bd9497fe8d
  have hBridge3 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge10 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78119840471400809449 : Int) * (78119840471400809449 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6102709475277111842271459469172407683601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082E2AtanP1 * (q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (6102709475277111842271459469172407683601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6102709475277111842271459469172407683601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6102709475277111842271459469172407683601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E2AtanP1 * (q11EdgeS005G029082E2AtanDown ^ 2)) = q11EdgeS005G029082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2AtanDown ^ 2) 1 q11EdgeS005G029082E2AtanP1 q11EdgeS005G029082E2AtanP2 q11EdgeS005G029082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06fdec437e4be2c7 : q11EdgeS005G029082E2AtanP3 = N3.frac (476742690651954119258064226327903029216149588025738483145849) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanP3_exact : (q11EdgeS005G029082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G029082E2AtanP3 = N3.frac (476742690651954119258064226327903029216149588025738483145849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_06fdec437e4be2c7
  have hBridge2 : q11EdgeS005G029082E2AtanP2 = N3.frac (6102709475277111842271459469172407683601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f191fc2c22a02459
  have hBridge3 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge10 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6102709475277111842271459469172407683601 : Int) * (78119840471400809449 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (476742690651954119258064226327903029216149588025738483145849 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082E2AtanP2 * (q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (476742690651954119258064226327903029216149588025738483145849) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476742690651954119258064226327903029216149588025738483145849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (476742690651954119258064226327903029216149588025738483145849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E2AtanP2 * (q11EdgeS005G029082E2AtanDown ^ 2)) = q11EdgeS005G029082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2AtanDown ^ 2) 2 q11EdgeS005G029082E2AtanP2 q11EdgeS005G029082E2AtanP3 q11EdgeS005G029082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b357fbf2bd4221c8 : q11EdgeS005G029082E2AtanP4 = N3.frac (37243062939637041756006273422320927789684356099908617963597419345102662524327201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanP4_exact : (q11EdgeS005G029082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G029082E2AtanP4 = N3.frac (37243062939637041756006273422320927789684356099908617963597419345102662524327201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b357fbf2bd4221c8
  have hBridge2 : q11EdgeS005G029082E2AtanP3 = N3.frac (476742690651954119258064226327903029216149588025738483145849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_06fdec437e4be2c7
  have hBridge3 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge10 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476742690651954119258064226327903029216149588025738483145849 : Int) * (78119840471400809449 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (37243062939637041756006273422320927789684356099908617963597419345102662524327201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082E2AtanP3 * (q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (37243062939637041756006273422320927789684356099908617963597419345102662524327201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37243062939637041756006273422320927789684356099908617963597419345102662524327201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (37243062939637041756006273422320927789684356099908617963597419345102662524327201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E2AtanP3 * (q11EdgeS005G029082E2AtanDown ^ 2)) = q11EdgeS005G029082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2AtanDown ^ 2) 3 q11EdgeS005G029082E2AtanP3 q11EdgeS005G029082E2AtanP4 q11EdgeS005G029082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bac44d7dbd35b9a8 : q11EdgeS005G029082E2AtanP5 = N3.frac (2909422135510785376157484028793132956385796333337769147646639446623050275223323637740760205528522249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanP5_exact : (q11EdgeS005G029082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G029082E2AtanP5 = N3.frac (2909422135510785376157484028793132956385796333337769147646639446623050275223323637740760205528522249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bac44d7dbd35b9a8
  have hBridge2 : q11EdgeS005G029082E2AtanP4 = N3.frac (37243062939637041756006273422320927789684356099908617963597419345102662524327201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b357fbf2bd4221c8
  have hBridge3 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge10 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37243062939637041756006273422320927789684356099908617963597419345102662524327201 : Int) * (78119840471400809449 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2909422135510785376157484028793132956385796333337769147646639446623050275223323637740760205528522249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082E2AtanP4 * (q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (2909422135510785376157484028793132956385796333337769147646639446623050275223323637740760205528522249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2909422135510785376157484028793132956385796333337769147646639446623050275223323637740760205528522249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2909422135510785376157484028793132956385796333337769147646639446623050275223323637740760205528522249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E2AtanP4 * (q11EdgeS005G029082E2AtanDown ^ 2)) = q11EdgeS005G029082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2AtanDown ^ 2) 4 q11EdgeS005G029082E2AtanP4 q11EdgeS005G029082E2AtanP5 q11EdgeS005G029082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04aff5a565dfe4a8 : q11EdgeS005G029082E2AtanP6 = N3.frac (227283593090064821568384860522224856123957886045875996832972450232405856375161336170223140809344880035073153035405930801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanP6_exact : (q11EdgeS005G029082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G029082E2AtanP6 = N3.frac (227283593090064821568384860522224856123957886045875996832972450232405856375161336170223140809344880035073153035405930801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_04aff5a565dfe4a8
  have hBridge2 : q11EdgeS005G029082E2AtanP5 = N3.frac (2909422135510785376157484028793132956385796333337769147646639446623050275223323637740760205528522249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bac44d7dbd35b9a8
  have hBridge3 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8838542893 : Int) * (8838542893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (78119840471400809449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E2AtanDown ^ 2) = (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanDown) := pow_two q11EdgeS005G029082E2AtanDown
  have hBridge10 : (q11EdgeS005G029082E2AtanDown ^ 2) = N3.frac (78119840471400809449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2909422135510785376157484028793132956385796333337769147646639446623050275223323637740760205528522249 : Int) * (78119840471400809449 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (227283593090064821568384860522224856123957886045875996832972450232405856375161336170223140809344880035073153035405930801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082E2AtanP5 * (q11EdgeS005G029082E2AtanDown ^ 2)) = N3.frac (227283593090064821568384860522224856123957886045875996832972450232405856375161336170223140809344880035073153035405930801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227283593090064821568384860522224856123957886045875996832972450232405856375161336170223140809344880035073153035405930801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (227283593090064821568384860522224856123957886045875996832972450232405856375161336170223140809344880035073153035405930801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E2AtanP5 * (q11EdgeS005G029082E2AtanDown ^ 2)) = q11EdgeS005G029082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E2AtanDown ^ 2) 5 q11EdgeS005G029082E2AtanP5 q11EdgeS005G029082E2AtanP6 q11EdgeS005G029082E2AtanP5_exact hBridge19
def q11EdgeS005G029082E2AtanSeries : QI := ⟨((74055220855861797209336185261261225117725067950676964533987909583526493357628526179287770793407578733756938354988551922802441904609651385968828667174907 : Rat) / (45045 * 2 ^ 494)), ((74055220857957186044754875053651815356456387041304912060437688693293418287950206535604462371089076908921100448284657041010853057599265694976941733404677 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G029082E2AtanShifted : QI := ⟨((60888541637212268670163704979177474189635972161821411213775708922275615905740874374038901644209240935610288764351010498619915271272708452398383264437939154639888871691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((60888541637412100522125460592531860871473251781973209714367200301049518116967601833106080839329743964628840138709830569070015119728476087764315876381607423350523530997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G029082E2AtanPositive : QI := ⟨((284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G029082E2AtanValue : QI := ⟨((-88900621419 : Rat) / 68719476736), ((-711204971351 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_485a70f187675f32 : q11EdgeS005G029082E2AtanSeries.lo = N3.frac (74055220855861797209336185261261225117725067950676964533987909583526493357628526179287770793407578733756938354988551922802441904609651385968828667174907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52eceb7d78dea9bf : q11EdgeS005G029082E2AtanSeries.hi = N3.frac (74055220857957186044754875053651815356456387041304912060437688693293418287950206535604462371089076908921100448284657041010853057599265694976941733404677) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanSeries_exact : atser q11EdgeS005G029082E2AtanRatio = q11EdgeS005G029082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082E2AtanRatio q11EdgeS005G029082E2AtanDown q11EdgeS005G029082E2AtanUp q11EdgeS005G029082E2AtanH0 q11EdgeS005G029082E2AtanP6 q11EdgeS005G029082E2AtanSeries
    q11EdgeS005G029082E2AtanDown_exact q11EdgeS005G029082E2AtanUp_exact q11EdgeS005G029082E2AtanH0_exact q11EdgeS005G029082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E2AtanDown = N3.frac (8838542893) (274877906944) := by simp only [q11EdgeS005G029082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082E2AtanUp = N3.frac (35354171573) (1099511627776) := by simp only [q11EdgeS005G029082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082E2AtanH0 = N3.frac (8530058013391633628029470806281825556742378824699320152119387559045162313657027328893453681609536878485020792196942573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1bcbfb3bfe94a644
  have hBridge7 : q11EdgeS005G029082E2AtanP6 = N3.frac (227283593090064821568384860522224856123957886045875996832972450232405856375161336170223140809344880035073153035405930801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_04aff5a565dfe4a8
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (8838542893 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8838542893 : Int) * (8530058013391633628029470806281825556742378824699320152119387559045162313657027328893453681609536878485020792196942573 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (75393283631140322228679684789413209029611120592959868992446491797511237233404755737298008591814656978355185129829516634918283689 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanH0) = N3.frac (75393283631140322228679684789413209029611120592959868992446491797511237233404755737298008591814656978355185129829516634918283689) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8838542893 : Int) * (227283593090064821568384860522224856123957886045875996832972450232405856375161336170223140809344880035073153035405930801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2008855786401696337582561122457506770642355500742081163767359158066426980156260969535709579424573457419933407496188467051228347293 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanP6) = N3.frac (2008855786401696337582561122457506770642355500742081163767359158066426980156260969535709579424573457419933407496188467051228347293) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2008855786401696337582561122457506770642355500742081163767359158066426980156260969535709579424573457419933407496188467051228347293 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2008855786401696337582561122457506770642355500742081163767359158066426980156260969535709579424573457419933407496188467051228347293 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanP6) / (13 : Rat)) = N3.frac (2008855786401696337582561122457506770642355500742081163767359158066426980156260969535709579424573457419933407496188467051228347293) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((75393283631140322228679684789413209029611120592959868992446491797511237233404755737298008591814656978355185129829516634918283689 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2008855786401696337582561122457506770642355500742081163767359158066426980156260969535709579424573457419933407496188467051228347293 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (74055220855861797209336185261261225117725067950676964533987909583526493357628526179287770793407578733756938354988551922802441904609651385968828667174907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanH0) - ((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanP6) / (13 : Rat))) = N3.frac (74055220855861797209336185261261225117725067950676964533987909583526493357628526179287770793407578733756938354988551922802441904609651385968828667174907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((75393283631140322228679684789413209029611120592959868992446491797511237233404755737298008591814656978355185129829516634918283689 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2008855786401696337582561122457506770642355500742081163767359158066426980156260969535709579424573457419933407496188467051228347293 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (74055220855861797223257555861024980737172216529307486454539433203669115822536325144688109765890467252639405740400845982722580418558237462633841113915397 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanH0) + ((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanP6) / (13 : Rat))) = N3.frac (74055220855861797223257555861024980737172216529307486454539433203669115822536325144688109765890467252639405740400845982722580418558237462633841113915397) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((35354171573 : Int) * 274877906944 - (8838542893 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082E2AtanUp - q11EdgeS005G029082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((74055220855861797223257555861024980737172216529307486454539433203669115822536325144688109765890467252639405740400845982722580418558237462633841113915397 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (74055220857957186044754875053651815356456387041304912060437688693293418287950206535604462371089076908921100448284657041010853057599265694976941733404677 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanH0) + ((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G029082E2AtanUp - q11EdgeS005G029082E2AtanDown)) = N3.frac (74055220857957186044754875053651815356456387041304912060437688693293418287950206535604462371089076908921100448284657041010853057599265694976941733404677) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082E2AtanSeries.lo = N3.frac (74055220855861797209336185261261225117725067950676964533987909583526493357628526179287770793407578733756938354988551922802441904609651385968828667174907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_485a70f187675f32
  have hBridge52 : q11EdgeS005G029082E2AtanSeries.hi = N3.frac (74055220857957186044754875053651815356456387041304912060437688693293418287950206535604462371089076908921100448284657041010853057599265694976941733404677) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_52eceb7d78dea9bf
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (74055220855861797209336185261261225117725067950676964533987909583526493357628526179287770793407578733756938354988551922802441904609651385968828667174907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (74055220855861797209336185261261225117725067950676964533987909583526493357628526179287770793407578733756938354988551922802441904609651385968828667174907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanH0) - ((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanP6) / (13 : Rat))) = q11EdgeS005G029082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (74055220857957186044754875053651815356456387041304912060437688693293418287950206535604462371089076908921100448284657041010853057599265694976941733404677 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (74055220857957186044754875053651815356456387041304912060437688693293418287950206535604462371089076908921100448284657041010853057599265694976941733404677 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanH0) + ((q11EdgeS005G029082E2AtanDown * q11EdgeS005G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G029082E2AtanUp - q11EdgeS005G029082E2AtanDown)) = q11EdgeS005G029082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_141891908308f408 : q11EdgeS005G029082E2AtanShifted.lo = N3.frac (60888541637212268670163704979177474189635972161821411213775708922275615905740874374038901644209240935610288764351010498619915271272708452398383264437939154639888871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b09de4a735ceacb : q11EdgeS005G029082E2AtanShifted.hi = N3.frac (60888541637412100522125460592531860871473251781973209714367200301049518116967601833106080839329743964628840138709830569070015119728476087764315876381607423350523530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanShifted_exact : atanS q11EdgeS005G029082E2AtanReduced = q11EdgeS005G029082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082E2AtanReduced q11EdgeS005G029082E2AtanRatio q11EdgeS005G029082E2AtanIndex q11EdgeS005G029082E2AtanSeries q11EdgeS005G029082E2AtanShifted
    q11EdgeS005G029082E2AtanIndex_exact q11EdgeS005G029082E2AtanRatio_exact q11EdgeS005G029082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082E2AtanSeries.lo = N3.frac (74055220855861797209336185261261225117725067950676964533987909583526493357628526179287770793407578733756938354988551922802441904609651385968828667174907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_485a70f187675f32
  have hBridge9 : q11EdgeS005G029082E2AtanSeries.hi = N3.frac (74055220857957186044754875053651815356456387041304912060437688693293418287950206535604462371089076908921100448284657041010853057599265694976941733404677) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_52eceb7d78dea9bf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (74055220855861797209336185261261225117725067950676964533987909583526493357628526179287770793407578733756938354988551922802441904609651385968828667174907 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (60888541637212268670163704979177474189635972161821411213775708922275615905740874374038901644209240935610288764351010498619915271272708452398383264437939154639888871691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G029082E2AtanSeries.lo) = N3.frac (60888541637212268670163704979177474189635972161821411213775708922275615905740874374038901644209240935610288764351010498619915271272708452398383264437939154639888871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (74055220857957186044754875053651815356456387041304912060437688693293418287950206535604462371089076908921100448284657041010853057599265694976941733404677 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (60888541637412100522125460592531860871473251781973209714367200301049518116967601833106080839329743964628840138709830569070015119728476087764315876381607423350523530997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G029082E2AtanSeries.hi) = N3.frac (60888541637412100522125460592531860871473251781973209714367200301049518116967601833106080839329743964628840138709830569070015119728476087764315876381607423350523530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082E2AtanShifted.lo = N3.frac (60888541637212268670163704979177474189635972161821411213775708922275615905740874374038901644209240935610288764351010498619915271272708452398383264437939154639888871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_141891908308f408
  have hBridge21 : q11EdgeS005G029082E2AtanShifted.hi = N3.frac (60888541637412100522125460592531860871473251781973209714367200301049518116967601833106080839329743964628840138709830569070015119728476087764315876381607423350523530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2b09de4a735ceacb
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (60888541637212268670163704979177474189635972161821411213775708922275615905740874374038901644209240935610288764351010498619915271272708452398383264437939154639888871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (60888541637212268670163704979177474189635972161821411213775708922275615905740874374038901644209240935610288764351010498619915271272708452398383264437939154639888871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G029082E2AtanSeries.lo) = q11EdgeS005G029082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (60888541637412100522125460592531860871473251781973209714367200301049518116967601833106080839329743964628840138709830569070015119728476087764315876381607423350523530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (60888541637412100522125460592531860871473251781973209714367200301049518116967601833106080839329743964628840138709830569070015119728476087764315876381607423350523530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G029082E2AtanSeries.hi) = q11EdgeS005G029082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_13bff909329b0d4a : q11EdgeS005G029082E2AtanPositive.lo = N3.frac (284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_575dbd8bcda624a9 : q11EdgeS005G029082E2AtanPositive.hi = N3.frac (284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E2AtanPositive_exact : atanP q11EdgeS005G029082E2AtanMagnitude = q11EdgeS005G029082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082E2AtanMagnitude q11EdgeS005G029082E2AtanReduced q11EdgeS005G029082E2AtanShifted q11EdgeS005G029082E2AtanPositive
    q11EdgeS005G029082E2AtanReduced_exact q11EdgeS005G029082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E2AtanMagnitude = N3.frac (3818193839042337239) (1086050648250000000) := by simp only [q11EdgeS005G029082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1086050648250000000 < (3818193839042337239 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082E2AtanShifted.lo = N3.frac (60888541637212268670163704979177474189635972161821411213775708922275615905740874374038901644209240935610288764351010498619915271272708452398383264437939154639888871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_141891908308f408
  have hBridge24 : q11EdgeS005G029082E2AtanShifted.hi = N3.frac (60888541637412100522125460592531860871473251781973209714367200301049518116967601833106080839329743964628840138709830569070015119728476087764315876381607423350523530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2b09de4a735ceacb
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (60888541637412100522125460592531860871473251781973209714367200301049518116967601833106080839329743964628840138709830569070015119728476087764315876381607423350523530997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082E2AtanShifted.hi) = N3.frac (284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (60888541637212268670163704979177474189635972161821411213775708922275615905740874374038901644209240935610288764351010498619915271272708452398383264437939154639888871691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082E2AtanShifted.lo) = N3.frac (284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082E2AtanPositive.lo = N3.frac (284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_13bff909329b0d4a
  have hBridge46 : q11EdgeS005G029082E2AtanPositive.hi = N3.frac (284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_575dbd8bcda624a9
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082E2AtanShifted.hi) = q11EdgeS005G029082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082E2AtanShifted.lo) = q11EdgeS005G029082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082E2AtanValue_exact : atanI q11EdgeS005G029082E2AtanArgument = q11EdgeS005G029082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082E2AtanArgument q11EdgeS005G029082E2AtanMagnitude q11EdgeS005G029082E2AtanPositive q11EdgeS005G029082E2AtanValue
    q11EdgeS005G029082E2AtanMagnitude_exact q11EdgeS005G029082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E2AtanArgument = N3.frac (-3818193839042337239) (1086050648250000000) := by simp only [q11EdgeS005G029082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3818193839042337239 : Int) * 1 < (0 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082E2AtanPositive.lo = N3.frac (284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_13bff909329b0d4a
  have hBridge10 : q11EdgeS005G029082E2AtanPositive.hi = N3.frac (284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_575dbd8bcda624a9
  have hBridge11 : (-q11EdgeS005G029082E2AtanPositive.hi) = N3.frac (-284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1422409942704 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206165695266320151229901642650461647612631458121901045056120605672735712085439609351115953639772289315488881558601830427911833140399311159886074027618464082281036251136 rfl
  have hInt14 : (-284242810585654995631116876492619445397570941054273651277426372030169385709930031371684213578385074386863882108996857091414987730557199845653106142969846021227914694389 : Int) * 1099511627776 < ((-1422409942704 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13551747622717145742885931124590190266189797091135869772708652524646897250710925583757778254751141685908624866966546647596688835340596358273052500381535917718963748863 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082E2AtanPositive.hi)) = N3.frac (-1422409942704) 1099511627776 := root129_rdn_cert (-1422409942704 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082E2AtanPositive.lo) = N3.frac (-284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1422409942702 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206165698417154844003629625673076451334949822132786981695623862207813643530653403249193870793455699158695908896916704813755832182889082518761251332682354496822398943231 rfl
  have hInt19 : (-284242810585455163778056533664819872230869723565246593587440774375330298924559157621630121336583818683170962075165419865957900349973590324909630921147478214926484402443 : Int) * 1099511627776 ≤ (-1422409942702 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13551744471882452969157948101975386543871433080249933133205395989568965805497131685679861101067731842701597528651672261752689792850824999397875195317645503177601056768 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082E2AtanPositive.lo)) = N3.frac (-1422409942702) 1099511627776 := root129_rup_cert (-1422409942702 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082E2AtanValue.lo = N3.frac (-88900621419) (68719476736) := by simp only [q11EdgeS005G029082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082E2AtanValue.hi = N3.frac (-711204971351) (549755813888) := by simp only [q11EdgeS005G029082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1422409942704 : Int) * 68719476736 = (-88900621419 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082E2AtanPositive.hi)) = q11EdgeS005G029082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1422409942702 : Int) * 549755813888 = (-711204971351 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082E2AtanPositive.lo)) = q11EdgeS005G029082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082E2 : EV := ⟨⟨((-100413235893 : Rat) / 549755813888), ((-200826471781 : Rat) / 1099511627776)⟩, ⟨((398068140471 : Rat) / 549755813888), ((796136280943 : Rat) / 1099511627776)⟩, ⟨((-88900621419 : Rat) / 68719476736), ((-711204971351 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G029082E2AtU_exact : edge q11EdgeS005G029082E2U q11EdgeS005G029082Y = q11EdgeS005G029082E2 := by
  refine q11Edge082_exact q11EdgeS005G029082E2U q11EdgeS005G029082Y q11EdgeS005G029082E2LogArgument q11EdgeS005G029082E2AtanArgument q11EdgeS005G029082E2LogValue q11EdgeS005G029082E2AtanValue q11EdgeS005G029082E2
    q11EdgeS005G029082E2LogArgument_exact q11EdgeS005G029082E2AtanArgument_exact q11EdgeS005G029082E2LogValue_exact q11EdgeS005G029082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E2U = N3.frac (-3818193839042337239) (1924364635402445000) := by simp only [q11EdgeS005G029082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-3818193839042337239 : Int) * 1 < (0 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082E2LogValue.lo = N3.frac (398068140471) (274877906944) := by simp only [q11EdgeS005G029082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082E2LogValue.hi = N3.frac (796136280943) (549755813888) := by simp only [q11EdgeS005G029082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (398068140471 : Int) * (549755813888 : Int) = (398068140471 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.lo) = N3.frac (398068140471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (796136280943 : Int) * (1099511627776 : Int) = (796136280943 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.hi) = N3.frac (796136280943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082E2AtanValue.lo = N3.frac (-88900621419) (68719476736) := by simp only [q11EdgeS005G029082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082E2AtanValue.hi = N3.frac (-711204971351) (549755813888) := by simp only [q11EdgeS005G029082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((796136280943 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303375346833 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.hi) - (1 : Rat)) = N3.frac (-303375346833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3818193839042337239 : Int) * (-303375346833 : Int) * (2115861292705911058800312320000 : Int) = (1158345880195092836452576614087 : Int) * 1924364635402445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.hi) - (1 : Rat))) = N3.frac (1158345880195092836452576614087) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1653016634926493014687744 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-88900621419 : Int) * (1653016634926493014687744 : Int) = (-1206882219024159810834375 : Int) * 384872927080489 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082E2AtanValue.lo) = N3.frac (-1206882219024159810834375) (1653016634926493014687744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1653016634926493014687744 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1158345880195092836452576614087 : Int) * 1653016634926493014687744 + (-1206882219024159810834375 : Int) * 2115861292705911058800312320000) * (2115861292705911058800312320000 : Int) = (-386463360155831721415423385913 : Int) * 2115861292705911058800312320000 * 1653016634926493014687744 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E2AtanValue.lo)) = N3.frac (-386463360155831721415423385913) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((398068140471 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-151687673417 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.lo) - (1 : Rat)) = N3.frac (-151687673417) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3818193839042337239 : Int) * (-151687673417 : Int) * (1057930646352955529400156160000 : Int) = (579172940099455515145809475663 : Int) * 1924364635402445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.lo) - (1 : Rat))) = N3.frac (579172940099455515145809475663) (1057930646352955529400156160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-711204971351 : Int) * (13224133079411944117501952 : Int) = (-9655057752179702853571875 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082E2AtanValue.hi) = N3.frac (-9655057752179702853571875) (13224133079411944117501952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((579172940099455515145809475663 : Int) * 13224133079411944117501952 + (-9655057752179702853571875 : Int) * 1057930646352955529400156160000) * (1057930646352955529400156160000 : Int) = (-193231680074920713139940524337 : Int) * 1057930646352955529400156160000 * 13224133079411944117501952 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E2AtanValue.hi)) = N3.frac (-193231680074920713139940524337) (1057930646352955529400156160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2115861292705911058800312320000 : Nat) := by decide +kernel
  have hInt79 : (-200826471786 : Int) * 2115861292705911058800312320000 ≤ (-386463360155831721415423385913 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-386463360155831721415423385913 : Int) * 1099511627776 < ((-200826471786 : Int)+1) * 2115861292705911058800312320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E2AtanValue.lo))) = N3.frac (-200826471786) 1099511627776 := root129_rdn_cert (-200826471786 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1057930646352955529400156160000 : Nat) := by decide +kernel
  have hInt83 : ((-200826471781 : Int)-1) * 1057930646352955529400156160000 < (-193231680074920713139940524337 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-193231680074920713139940524337 : Int) * 1099511627776 ≤ (-200826471781 : Int) * 1057930646352955529400156160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E2AtanValue.hi))) = N3.frac (-200826471781) 1099511627776 := root129_rup_cert (-200826471781 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082E2.g.lo = N3.frac (-100413235893) (549755813888) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-200826471786 : Int) * 549755813888 = (-100413235893 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E2AtanValue.lo))) = q11EdgeS005G029082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082E2.g.hi = N3.frac (-200826471781) (1099511627776) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-200826471781 : Int) * 1099511627776 = (-200826471781 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E2AtanValue.hi))) = q11EdgeS005G029082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082E2.l.lo = N3.frac (398068140471) (549755813888) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (398068140471 : Int) * 549755813888 = (398068140471 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.lo) = q11EdgeS005G029082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082E2.l.hi = N3.frac (796136280943) (1099511627776) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (796136280943 : Int) * 1099511627776 = (796136280943 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E2LogValue.hi) = q11EdgeS005G029082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082E2.a.lo = N3.frac (-88900621419) (68719476736) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-88900621419 : Int) * 68719476736 = (-88900621419 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082E2AtanValue.lo = q11EdgeS005G029082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082E2.a.hi = N3.frac (-711204971351) (549755813888) := by simp only [q11EdgeS005G029082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-711204971351 : Int) * 549755813888 = (-711204971351 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082E2AtanValue.hi = q11EdgeS005G029082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082E2_exact : edge (q11EdgeS005G029082X - 2) q11EdgeS005G029082Y = q11EdgeS005G029082E2 := by
  rw [q11EdgeS005G029082E2U_exact]
  exact q11EdgeS005G029082E2AtU_exact

end Li2Lean.P0.Q11Data
end
