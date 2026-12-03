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

def q11EdgeS005G029082P08U : Rat := ((-2374920362490503489 : Rat) / 1924364635402445000)
def q11EdgeS005G029082P08LogArgument : Rat := ((6819752738736269719619379708721173121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082P08AtanArgument : Rat := ((-2374920362490503489 : Rat) / 1086050648250000000)
theorem q11EdgeS005G029082P08U_exact : q11EdgeS005G029082X - pinnedEdge 8 = q11EdgeS005G029082P08U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 32 - (40 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (-2374920362490503489 : Int) * 1924364635402445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - pinnedEdge 8) = N3.frac (-2374920362490503489) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082P08U = N3.frac (-2374920362490503489) (1924364635402445000) := by simp only [q11EdgeS005G029082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2374920362490503489 : Int) * 1924364635402445000 = (-2374920362490503489 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - pinnedEdge 8) = q11EdgeS005G029082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082P08LogArgument_exact : q11EdgeS005G029082P08U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082P08LogArgument := by
  have hBridge1 : q11EdgeS005G029082P08U = N3.frac (-2374920362490503489) (1924364635402445000) := by simp only [q11EdgeS005G029082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2374920362490503489 : Int) * (-2374920362490503489 : Int) * (3703179249987585076227111978025000000 : Int) = (5640246728172024491556879708721173121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P08U * q11EdgeS005G029082P08U) = N3.frac (5640246728172024491556879708721173121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08U ^ 2) = (q11EdgeS005G029082P08U * q11EdgeS005G029082P08U) := pow_two q11EdgeS005G029082P08U
  have hBridge8 : (q11EdgeS005G029082P08U ^ 2) = N3.frac (5640246728172024491556879708721173121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5640246728172024491556879708721173121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (6819752738736269719619379708721173121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082P08U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (6819752738736269719619379708721173121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082P08LogArgument = N3.frac (6819752738736269719619379708721173121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6819752738736269719619379708721173121 : Int) * 3703179249987585076227111978025000000 = (6819752738736269719619379708721173121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082P08U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082P08AtanArgument_exact : q11EdgeS005G029082P08U / q11EdgeS005G029082Y = q11EdgeS005G029082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G029082P08U = N3.frac (-2374920362490503489) (1924364635402445000) := by simp only [q11EdgeS005G029082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2374920362490503489 : Int) * 384872927080489 * (1086050648250000000 : Int) = (-2374920362490503489 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P08U / q11EdgeS005G029082Y) = N3.frac (-2374920362490503489) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082P08AtanArgument = N3.frac (-2374920362490503489) (1086050648250000000) := by simp only [q11EdgeS005G029082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2374920362490503489 : Int) * 1086050648250000000 = (-2374920362490503489 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P08U / q11EdgeS005G029082Y) = q11EdgeS005G029082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082P08LogK : Int := 1
def q11EdgeS005G029082P08LogDown : Rat := ((1012427015897 : Rat) / 1099511627776)
def q11EdgeS005G029082P08LogUp : Rat := ((506213507949 : Rat) / 549755813888)
def q11EdgeS005G029082P08LogY : Rat := ((-87084611879 : Rat) / 2111938643673)
theorem q11EdgeS005G029082P08LogK_exact : logRed q11EdgeS005G029082P08LogArgument = q11EdgeS005G029082P08LogK := by
  have hBridge1 : q11EdgeS005G029082P08LogArgument = N3.frac (6819752738736269719619379708721173121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-572251267916286515644142159571806719 : Int) * 6819752738736269719619379708721173121 + (1053854509373393503390029560202223166 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082P08LogArgument.num = (6819752738736269719619379708721173121 : Int) ∧ q11EdgeS005G029082P08LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (-572251267916286515644142159571806719) (1053854509373393503390029560202223166) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 122 ≤ 6819752738736269719619379708721173121 := by decide +kernel
  have hInt6 : (6819752738736269719619379708721173121 : Nat) < 2 ^ (122 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6819752738736269719619379708721173121 = 122 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7406358499975170152454223956050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6819752738736269719619379708721173121 : Int) * 1 * (7406358499975170152454223956050000000 : Int) = (6819752738736269719619379708721173121 : Int) * 3703179249987585076227111978025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P08LogArgument / pow2z (1 : Int)) = N3.frac (6819752738736269719619379708721173121) (7406358499975170152454223956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7406358499975170152454223956050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6819752738736269719619379708721173121 : Int) * 3 ≤ (4 : Int) * 7406358499975170152454223956050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G029082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7406358499975170152454223956050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7406358499975170152454223956050000000 ≤ (6819752738736269719619379708721173121 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (122 : Int) - 121 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6819752738736269719619379708721173121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G029082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G029082P08LogDown_exact : rdn (q11EdgeS005G029082P08LogArgument / pow2z q11EdgeS005G029082P08LogK) = q11EdgeS005G029082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P08LogArgument = N3.frac (6819752738736269719619379708721173121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7406358499975170152454223956050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6819752738736269719619379708721173121 : Int) * 1 * (7406358499975170152454223956050000000 : Int) = (6819752738736269719619379708721173121 : Int) * 3703179249987585076227111978025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P08LogArgument / pow2z q11EdgeS005G029082P08LogK) = N3.frac (6819752738736269719619379708721173121) (7406358499975170152454223956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7406358499975170152454223956050000000 : Nat) := by decide +kernel
  have hInt17 : (1012427015897 : Int) * 7406358499975170152454223956050000000 ≤ (6819752738736269719619379708721173121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6819752738736269719619379708721173121 : Int) * 1099511627776 < ((1012427015897 : Int)+1) * 7406358499975170152454223956050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G029082P08LogArgument / pow2z q11EdgeS005G029082P08LogK)) = N3.frac (1012427015897) 1099511627776 := root129_rdn_cert (1012427015897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P08LogDown = N3.frac (1012427015897) (1099511627776) := by simp only [q11EdgeS005G029082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1012427015897 : Int) * 1099511627776 = (1012427015897 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G029082P08LogArgument / pow2z q11EdgeS005G029082P08LogK)) = q11EdgeS005G029082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P08LogUp_exact : rup (q11EdgeS005G029082P08LogArgument / pow2z q11EdgeS005G029082P08LogK) = q11EdgeS005G029082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G029082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G029082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P08LogArgument = N3.frac (6819752738736269719619379708721173121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7406358499975170152454223956050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6819752738736269719619379708721173121 : Int) * 1 * (7406358499975170152454223956050000000 : Int) = (6819752738736269719619379708721173121 : Int) * 3703179249987585076227111978025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P08LogArgument / pow2z q11EdgeS005G029082P08LogK) = N3.frac (6819752738736269719619379708721173121) (7406358499975170152454223956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7406358499975170152454223956050000000 : Nat) := by decide +kernel
  have hInt17 : ((1012427015898 : Int)-1) * 7406358499975170152454223956050000000 < (6819752738736269719619379708721173121 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6819752738736269719619379708721173121 : Int) * 1099511627776 ≤ (1012427015898 : Int) * 7406358499975170152454223956050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G029082P08LogArgument / pow2z q11EdgeS005G029082P08LogK)) = N3.frac (1012427015898) 1099511627776 := root129_rup_cert (1012427015898 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G029082P08LogUp = N3.frac (506213507949) (549755813888) := by simp only [q11EdgeS005G029082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1012427015898 : Int) * 549755813888 = (506213507949 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G029082P08LogArgument / pow2z q11EdgeS005G029082P08LogK)) = q11EdgeS005G029082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G029082P08LogY_exact : logCoordinate q11EdgeS005G029082P08LogDown = q11EdgeS005G029082P08LogY := by
  have hBridge1 : q11EdgeS005G029082P08LogDown = N3.frac (1012427015897) (1099511627776) := by simp only [q11EdgeS005G029082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1012427015897 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-87084611879 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082P08LogDown - (1 : Rat)) = N3.frac (-87084611879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1012427015897 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2111938643673 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P08LogDown + (1 : Rat)) = N3.frac (2111938643673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-87084611879 : Int) * 1099511627776 * (2111938643673 : Int) = (-87084611879 : Int) * 1099511627776 * (2111938643673 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082P08LogDown - (1 : Rat)) / (q11EdgeS005G029082P08LogDown + (1 : Rat))) = N3.frac (-87084611879) (2111938643673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082P08LogDown = ((q11EdgeS005G029082P08LogDown - (1 : Rat)) / (q11EdgeS005G029082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082P08LogDown = N3.frac (-87084611879) (2111938643673) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-87084611879 : Int) * 2111938643673 = (-87084611879 : Int) * 2111938643673 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082P08LogDown = q11EdgeS005G029082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082P08LogH0 : Rat := ((680017392039451076791379136897699743827033201815318143770740325679914187223847956535926386537296882653936141402977997893969228 : Rat) / 679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865)
def q11EdgeS005G029082P08LogH1 : Rat := ((50843239639832625200639765322412911795438286538964892799043583493881696226003612565901384999740464843 : Rat) / 152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185)
def q11EdgeS005G029082P08LogH2 : Rat := ((6840791096223281493395298078277374589540343438352729892680136174366500434528 : Rat) / 34162410796240330475906989236299217121932556074181199299671099950619679709265)
def q11EdgeS005G029082P08LogH3 : Rat := ((219125348208668617090408972477812119291229776482135 : Rat) / 1531848842070761173303963106364191358280793309834157)
def q11EdgeS005G029082P08LogH4 : Rat := ((5459042971963100455937332 : Rat) / 49063133181032859492240219)
def q11EdgeS005G029082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P08LogP1 : Rat := ((7583729626116067910641 : Rat) / 4460284834639350862930929)
def q11EdgeS005G029082P08LogP2 : Rat := ((57512955042030555181125616460412567161030881 : Rat) / 19894140806113781471480040342392095562088224803041)
def q11EdgeS005G029082P08LogP3 : Rat := ((436162701037728605050848386456298549382947809499820449353349504721 : Rat) / 88733534535689170067290881133244719797227418374496621557587272599012155089)
def q11EdgeS005G029082P08LogP4 : Rat := ((3307739997666627859280756426503579915036734016796990495483821032106163600893998635636161 : Rat) / 395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681)
def q11EdgeS005G029082P08LogP5 : Rat := ((25085005815793499038417263274243890556164946639110404464335150850732952530918392127531424953959979853136289201 : Rat) / 1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649)
def q11EdgeS005G029082P08LogP6 : Rat := ((190237901776527021569303996795624889900076433735643841439185943600982415683595618829557968396463700538068429910011551944576001287841 : Rat) / 7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921)
theorem q11EdgeS005G029082P08LogH6_exact : hsum (q11EdgeS005G029082P08LogY ^ 2) 6 0 = q11EdgeS005G029082P08LogH6 := by
  have hBridge1 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge8 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082P08LogH5_exact : hsum (q11EdgeS005G029082P08LogY ^ 2) 5 1 = q11EdgeS005G029082P08LogH5 := by
  have hBridge1 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge8 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7583729626116067910641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4460284834639350862930929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH6)) = q11EdgeS005G029082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 5 0 q11EdgeS005G029082P08LogH6 q11EdgeS005G029082P08LogH5 q11EdgeS005G029082P08LogH6_exact hBridge32
theorem q11EdgeS005G029082P08LogH4_exact : hsum (q11EdgeS005G029082P08LogY ^ 2) 4 2 = q11EdgeS005G029082P08LogH4 := by
  have hBridge1 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge8 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P08LogH4 = N3.frac (5459042971963100455937332) (49063133181032859492240219) := by simp only [q11EdgeS005G029082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49063133181032859492240219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7583729626116067910641 : Int) * (1 : Int) * (49063133181032859492240219 : Int) = (7583729626116067910641 : Int) * 4460284834639350862930929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH5) = N3.frac (7583729626116067910641) (49063133181032859492240219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49063133181032859492240219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49063133181032859492240219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49063133181032859492240219 + (7583729626116067910641 : Int) * 9) * (49063133181032859492240219 : Int) = (5459042971963100455937332 : Int) * 9 * 49063133181032859492240219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH5)) = N3.frac (5459042971963100455937332) (49063133181032859492240219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49063133181032859492240219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49063133181032859492240219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5459042971963100455937332 : Int) * 49063133181032859492240219 = (5459042971963100455937332 : Int) * 49063133181032859492240219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH5)) = q11EdgeS005G029082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 4 1 q11EdgeS005G029082P08LogH5 q11EdgeS005G029082P08LogH4 q11EdgeS005G029082P08LogH5_exact hBridge32
theorem q11EdgeS005G029082P08LogH3_exact : hsum (q11EdgeS005G029082P08LogY ^ 2) 3 3 = q11EdgeS005G029082P08LogH3 := by
  have hBridge1 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge8 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P08LogH3 = N3.frac (219125348208668617090408972477812119291229776482135) (1531848842070761173303963106364191358280793309834157) := by simp only [q11EdgeS005G029082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P08LogH4 = N3.frac (5459042971963100455937332) (49063133181032859492240219) := by simp only [q11EdgeS005G029082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49063133181032859492240219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (218835548867251596186280443766313051182970472833451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7583729626116067910641 : Int) * (5459042971963100455937332 : Int) * (218835548867251596186280443766313051182970472833451 : Int) = (41399905916717272018361244499866872608471949812 : Int) * 4460284834639350862930929 * 49063133181032859492240219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH4) = N3.frac (41399905916717272018361244499866872608471949812) (218835548867251596186280443766313051182970472833451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (218835548867251596186280443766313051182970472833451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1531848842070761173303963106364191358280793309834157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 218835548867251596186280443766313051182970472833451 + (41399905916717272018361244499866872608471949812 : Int) * 7) * (1531848842070761173303963106364191358280793309834157 : Int) = (219125348208668617090408972477812119291229776482135 : Int) * 7 * 218835548867251596186280443766313051182970472833451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH4)) = N3.frac (219125348208668617090408972477812119291229776482135) (1531848842070761173303963106364191358280793309834157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1531848842070761173303963106364191358280793309834157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1531848842070761173303963106364191358280793309834157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (219125348208668617090408972477812119291229776482135 : Int) * 1531848842070761173303963106364191358280793309834157 = (219125348208668617090408972477812119291229776482135 : Int) * 1531848842070761173303963106364191358280793309834157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH4)) = q11EdgeS005G029082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 3 2 q11EdgeS005G029082P08LogH4 q11EdgeS005G029082P08LogH3 q11EdgeS005G029082P08LogH4_exact hBridge32
theorem q11EdgeS005G029082P08LogH2_exact : hsum (q11EdgeS005G029082P08LogY ^ 2) 2 4 = q11EdgeS005G029082P08LogH2 := by
  have hBridge1 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge8 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P08LogH2 = N3.frac (6840791096223281493395298078277374589540343438352729892680136174366500434528) (34162410796240330475906989236299217121932556074181199299671099950619679709265) := by simp only [q11EdgeS005G029082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P08LogH3 = N3.frac (219125348208668617090408972477812119291229776482135) (1531848842070761173303963106364191358280793309834157) := by simp only [q11EdgeS005G029082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1531848842070761173303963106364191358280793309834157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6832482159248066095181397847259843424386511214836239859934219990123935941853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7583729626116067910641 : Int) * (219125348208668617090408972477812119291229776482135 : Int) * (6832482159248066095181397847259843424386511214836239859934219990123935941853 : Int) = (1661787395043079642780046203506233030766444703298006549183236848512898535 : Int) * 4460284834639350862930929 * 1531848842070761173303963106364191358280793309834157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH3) = N3.frac (1661787395043079642780046203506233030766444703298006549183236848512898535) (6832482159248066095181397847259843424386511214836239859934219990123935941853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6832482159248066095181397847259843424386511214836239859934219990123935941853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34162410796240330475906989236299217121932556074181199299671099950619679709265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6832482159248066095181397847259843424386511214836239859934219990123935941853 + (1661787395043079642780046203506233030766444703298006549183236848512898535 : Int) * 5) * (34162410796240330475906989236299217121932556074181199299671099950619679709265 : Int) = (6840791096223281493395298078277374589540343438352729892680136174366500434528 : Int) * 5 * 6832482159248066095181397847259843424386511214836239859934219990123935941853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH3)) = N3.frac (6840791096223281493395298078277374589540343438352729892680136174366500434528) (34162410796240330475906989236299217121932556074181199299671099950619679709265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34162410796240330475906989236299217121932556074181199299671099950619679709265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34162410796240330475906989236299217121932556074181199299671099950619679709265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6840791096223281493395298078277374589540343438352729892680136174366500434528 : Int) * 34162410796240330475906989236299217121932556074181199299671099950619679709265 = (6840791096223281493395298078277374589540343438352729892680136174366500434528 : Int) * 34162410796240330475906989236299217121932556074181199299671099950619679709265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH3)) = q11EdgeS005G029082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 2 3 q11EdgeS005G029082P08LogH3 q11EdgeS005G029082P08LogH2 q11EdgeS005G029082P08LogH3_exact hBridge32
theorem q11EdgeS005G029082P08LogH1_exact : hsum (q11EdgeS005G029082P08LogY ^ 2) 1 5 = q11EdgeS005G029082P08LogH1 := by
  have hBridge1 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge8 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P08LogH1 = N3.frac (50843239639832625200639765322412911795438286538964892799043583493881696226003612565901384999740464843) (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185) := by simp only [q11EdgeS005G029082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P08LogH2 = N3.frac (6840791096223281493395298078277374589540343438352729892680136174366500434528) (34162410796240330475906989236299217121932556074181199299671099950619679709265) := by simp only [q11EdgeS005G029082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34162410796240330475906989236299217121932556074181199299671099950619679709265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7583729626116067910641 : Int) * (6840791096223281493395298078277374589540343438352729892680136174366500434528 : Int) * (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 : Int) = (51878710102499512902069637634292187209235749592721154960561324592679538692753949493746683575012448 : Int) * 4460284834639350862930929 * 34162410796240330475906989236299217121932556074181199299671099950619679709265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH2) = N3.frac (51878710102499512902069637634292187209235749592721154960561324592679538692753949493746683575012448) (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 + (51878710102499512902069637634292187209235749592721154960561324592679538692753949493746683575012448 : Int) * 3) * (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 : Int) = (50843239639832625200639765322412911795438286538964892799043583493881696226003612565901384999740464843 : Int) * 3 * 152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH2)) = N3.frac (50843239639832625200639765322412911795438286538964892799043583493881696226003612565901384999740464843) (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50843239639832625200639765322412911795438286538964892799043583493881696226003612565901384999740464843 : Int) * 152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 = (50843239639832625200639765322412911795438286538964892799043583493881696226003612565901384999740464843 : Int) * 152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH2)) = q11EdgeS005G029082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 1 4 q11EdgeS005G029082P08LogH2 q11EdgeS005G029082P08LogH1 q11EdgeS005G029082P08LogH2_exact hBridge32
theorem q11EdgeS005G029082P08LogH0_exact : hsum (q11EdgeS005G029082P08LogY ^ 2) 0 6 = q11EdgeS005G029082P08LogH0 := by
  have hBridge1 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge8 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P08LogH0 = N3.frac (680017392039451076791379136897699743827033201815318143770740325679914187223847956535926386537296882653936141402977997893969228) (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865) := by simp only [q11EdgeS005G029082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P08LogH1 = N3.frac (50843239639832625200639765322412911795438286538964892799043583493881696226003612565901384999740464843) (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185) := by simp only [q11EdgeS005G029082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7583729626116067910641 : Int) * (50843239639832625200639765322412911795438286538964892799043583493881696226003612565901384999740464843 : Int) * (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 : Int) = (385581382744317518010661024595254541965463217681002606807455618949790744427508271486837505060805992218638552799589126094363 : Int) * 4460284834639350862930929 * 152374082789190377063213087054335858824687152368116514932249066507867050061932575849222914948496357185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH1) = N3.frac (385581382744317518010661024595254541965463217681002606807455618949790744427508271486837505060805992218638552799589126094363) (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 + (385581382744317518010661024595254541965463217681002606807455618949790744427508271486837505060805992218638552799589126094363 : Int) * 1) * (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 : Int) = (680017392039451076791379136897699743827033201815318143770740325679914187223847956535926386537296882653936141402977997893969228 : Int) * 1 * 679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH1)) = N3.frac (680017392039451076791379136897699743827033201815318143770740325679914187223847956535926386537296882653936141402977997893969228) (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (680017392039451076791379136897699743827033201815318143770740325679914187223847956535926386537296882653936141402977997893969228 : Int) * 679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 = (680017392039451076791379136897699743827033201815318143770740325679914187223847956535926386537296882653936141402977997893969228 : Int) * 679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P08LogY ^ 2) * q11EdgeS005G029082P08LogH1)) = q11EdgeS005G029082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 0 5 q11EdgeS005G029082P08LogH1 q11EdgeS005G029082P08LogH0 q11EdgeS005G029082P08LogH1_exact hBridge32
theorem q11EdgeS005G029082P08LogP0_exact : (q11EdgeS005G029082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P08LogP0 := by
  have hBridge1 : q11EdgeS005G029082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082P08LogP1_exact : (q11EdgeS005G029082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P08LogP1 := by
  have hBridge1 : q11EdgeS005G029082P08LogP1 = N3.frac (7583729626116067910641) (4460284834639350862930929) := by simp only [q11EdgeS005G029082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge10 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7583729626116067910641 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 1 * 4460284834639350862930929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P08LogP0 * (q11EdgeS005G029082P08LogY ^ 2)) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7583729626116067910641 : Int) * 4460284834639350862930929 = (7583729626116067910641 : Int) * 4460284834639350862930929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P08LogP0 * (q11EdgeS005G029082P08LogY ^ 2)) = q11EdgeS005G029082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 0 q11EdgeS005G029082P08LogP0 q11EdgeS005G029082P08LogP1 q11EdgeS005G029082P08LogP0_exact hBridge19
theorem q11EdgeS005G029082P08LogP2_exact : (q11EdgeS005G029082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P08LogP2 := by
  have hBridge1 : q11EdgeS005G029082P08LogP2 = N3.frac (57512955042030555181125616460412567161030881) (19894140806113781471480040342392095562088224803041) := by simp only [q11EdgeS005G029082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P08LogP1 = N3.frac (7583729626116067910641) (4460284834639350862930929) := by simp only [q11EdgeS005G029082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge10 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge9.trans hBridge8
  have hInt11 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19894140806113781471480040342392095562088224803041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7583729626116067910641 : Int) * (7583729626116067910641 : Int) * (19894140806113781471480040342392095562088224803041 : Int) = (57512955042030555181125616460412567161030881 : Int) * 4460284834639350862930929 * 4460284834639350862930929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P08LogP1 * (q11EdgeS005G029082P08LogY ^ 2)) = N3.frac (57512955042030555181125616460412567161030881) (19894140806113781471480040342392095562088224803041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19894140806113781471480040342392095562088224803041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19894140806113781471480040342392095562088224803041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (57512955042030555181125616460412567161030881 : Int) * 19894140806113781471480040342392095562088224803041 = (57512955042030555181125616460412567161030881 : Int) * 19894140806113781471480040342392095562088224803041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P08LogP1 * (q11EdgeS005G029082P08LogY ^ 2)) = q11EdgeS005G029082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 1 q11EdgeS005G029082P08LogP1 q11EdgeS005G029082P08LogP2 q11EdgeS005G029082P08LogP1_exact hBridge19
theorem q11EdgeS005G029082P08LogP3_exact : (q11EdgeS005G029082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P08LogP3 := by
  have hBridge1 : q11EdgeS005G029082P08LogP3 = N3.frac (436162701037728605050848386456298549382947809499820449353349504721) (88733534535689170067290881133244719797227418374496621557587272599012155089) := by simp only [q11EdgeS005G029082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P08LogP2 = N3.frac (57512955042030555181125616460412567161030881) (19894140806113781471480040342392095562088224803041) := by simp only [q11EdgeS005G029082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge10 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge9.trans hBridge8
  have hInt11 : (19894140806113781471480040342392095562088224803041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (88733534535689170067290881133244719797227418374496621557587272599012155089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (57512955042030555181125616460412567161030881 : Int) * (7583729626116067910641 : Int) * (88733534535689170067290881133244719797227418374496621557587272599012155089 : Int) = (436162701037728605050848386456298549382947809499820449353349504721 : Int) * 19894140806113781471480040342392095562088224803041 * 4460284834639350862930929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P08LogP2 * (q11EdgeS005G029082P08LogY ^ 2)) = N3.frac (436162701037728605050848386456298549382947809499820449353349504721) (88733534535689170067290881133244719797227418374496621557587272599012155089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88733534535689170067290881133244719797227418374496621557587272599012155089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (88733534535689170067290881133244719797227418374496621557587272599012155089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (436162701037728605050848386456298549382947809499820449353349504721 : Int) * 88733534535689170067290881133244719797227418374496621557587272599012155089 = (436162701037728605050848386456298549382947809499820449353349504721 : Int) * 88733534535689170067290881133244719797227418374496621557587272599012155089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P08LogP2 * (q11EdgeS005G029082P08LogY ^ 2)) = q11EdgeS005G029082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 2 q11EdgeS005G029082P08LogP2 q11EdgeS005G029082P08LogP3 q11EdgeS005G029082P08LogP2_exact hBridge19
theorem q11EdgeS005G029082P08LogP4_exact : (q11EdgeS005G029082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P08LogP4 := by
  have hBridge1 : q11EdgeS005G029082P08LogP4 = N3.frac (3307739997666627859280756426503579915036734016796990495483821032106163600893998635636161) (395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681) := by simp only [q11EdgeS005G029082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P08LogP3 = N3.frac (436162701037728605050848386456298549382947809499820449353349504721) (88733534535689170067290881133244719797227418374496621557587272599012155089) := by simp only [q11EdgeS005G029082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge10 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge9.trans hBridge8
  have hInt11 : (88733534535689170067290881133244719797227418374496621557587272599012155089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (436162701037728605050848386456298549382947809499820449353349504721 : Int) * (7583729626116067910641 : Int) * (395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681 : Int) = (3307739997666627859280756426503579915036734016796990495483821032106163600893998635636161 : Int) * 88733534535689170067290881133244719797227418374496621557587272599012155089 * 4460284834639350862930929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P08LogP3 * (q11EdgeS005G029082P08LogY ^ 2)) = N3.frac (3307739997666627859280756426503579915036734016796990495483821032106163600893998635636161) (395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3307739997666627859280756426503579915036734016796990495483821032106163600893998635636161 : Int) * 395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681 = (3307739997666627859280756426503579915036734016796990495483821032106163600893998635636161 : Int) * 395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P08LogP3 * (q11EdgeS005G029082P08LogY ^ 2)) = q11EdgeS005G029082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 3 q11EdgeS005G029082P08LogP3 q11EdgeS005G029082P08LogP4 q11EdgeS005G029082P08LogP3_exact hBridge19
theorem q11EdgeS005G029082P08LogP5_exact : (q11EdgeS005G029082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P08LogP5 := by
  have hBridge1 : q11EdgeS005G029082P08LogP5 = N3.frac (25085005815793499038417263274243890556164946639110404464335150850732952530918392127531424953959979853136289201) (1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649) := by simp only [q11EdgeS005G029082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P08LogP4 = N3.frac (3307739997666627859280756426503579915036734016796990495483821032106163600893998635636161) (395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681) := by simp only [q11EdgeS005G029082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge10 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge9.trans hBridge8
  have hInt11 : (395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3307739997666627859280756426503579915036734016796990495483821032106163600893998635636161 : Int) * (7583729626116067910641 : Int) * (1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649 : Int) = (25085005815793499038417263274243890556164946639110404464335150850732952530918392127531424953959979853136289201 : Int) * 395776838413481498865488537803469763181005590566536402421426146773680649511513184023955623242847681 * 4460284834639350862930929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P08LogP4 * (q11EdgeS005G029082P08LogY ^ 2)) = N3.frac (25085005815793499038417263274243890556164946639110404464335150850732952530918392127531424953959979853136289201) (1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25085005815793499038417263274243890556164946639110404464335150850732952530918392127531424953959979853136289201 : Int) * 1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649 = (25085005815793499038417263274243890556164946639110404464335150850732952530918392127531424953959979853136289201 : Int) * 1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P08LogP4 * (q11EdgeS005G029082P08LogY ^ 2)) = q11EdgeS005G029082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 4 q11EdgeS005G029082P08LogP4 q11EdgeS005G029082P08LogP5 q11EdgeS005G029082P08LogP4_exact hBridge19
theorem q11EdgeS005G029082P08LogP6_exact : (q11EdgeS005G029082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P08LogP6 := by
  have hBridge1 : q11EdgeS005G029082P08LogP6 = N3.frac (190237901776527021569303996795624889900076433735643841439185943600982415683595618829557968396463700538068429910011551944576001287841) (7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921) := by simp only [q11EdgeS005G029082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P08LogP5 = N3.frac (25085005815793499038417263274243890556164946639110404464335150850732952530918392127531424953959979853136289201) (1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649) := by simp only [q11EdgeS005G029082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge10 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge9.trans hBridge8
  have hInt11 : (1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25085005815793499038417263274243890556164946639110404464335150850732952530918392127531424953959979853136289201 : Int) * (7583729626116067910641 : Int) * (7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921 : Int) = (190237901776527021569303996795624889900076433735643841439185943600982415683595618829557968396463700538068429910011551944576001287841 : Int) * 1765277430277160413697060976293777894246929191162693873153072389768738692154338826660881945538275523796668838571891970825649 * 4460284834639350862930929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P08LogP5 * (q11EdgeS005G029082P08LogY ^ 2)) = N3.frac (190237901776527021569303996795624889900076433735643841439185943600982415683595618829557968396463700538068429910011551944576001287841) (7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (190237901776527021569303996795624889900076433735643841439185943600982415683595618829557968396463700538068429910011551944576001287841 : Int) * 7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921 = (190237901776527021569303996795624889900076433735643841439185943600982415683595618829557968396463700538068429910011551944576001287841 : Int) * 7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P08LogP5 * (q11EdgeS005G029082P08LogY ^ 2)) = q11EdgeS005G029082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08LogY ^ 2) 5 q11EdgeS005G029082P08LogP5 q11EdgeS005G029082P08LogP6 q11EdgeS005G029082P08LogP5_exact hBridge19
def q11EdgeS005G029082P08LogPositive : QI := ⟨((671396443801 : Rat) / 1099511627776), ((671396443803 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P08LogPositive_exact : logPos q11EdgeS005G029082P08LogArgument q11EdgeS005G029082P08LogK = q11EdgeS005G029082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082P08LogArgument q11EdgeS005G029082P08LogK q11EdgeS005G029082P08LogDown q11EdgeS005G029082P08LogUp q11EdgeS005G029082P08LogY q11EdgeS005G029082P08LogH0 q11EdgeS005G029082P08LogP6 q11EdgeS005G029082P08LogPositive
    q11EdgeS005G029082P08LogDown_exact q11EdgeS005G029082P08LogUp_exact q11EdgeS005G029082P08LogY_exact q11EdgeS005G029082P08LogH0_exact q11EdgeS005G029082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P08LogDown = N3.frac (1012427015897) (1099511627776) := by simp only [q11EdgeS005G029082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P08LogUp = N3.frac (506213507949) (549755813888) := by simp only [q11EdgeS005G029082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P08LogY = N3.frac (-87084611879) (2111938643673) := by simp only [q11EdgeS005G029082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082P08LogH0 = N3.frac (680017392039451076791379136897699743827033201815318143770740325679914187223847956535926386537296882653936141402977997893969228) (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865) := by simp only [q11EdgeS005G029082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P08LogP6 = N3.frac (190237901776527021569303996795624889900076433735643841439185943600982415683595618829557968396463700538068429910011551944576001287841) (7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921) := by simp only [q11EdgeS005G029082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1012427015897 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2111938643673 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-87084611879 : Int) * 1 < (0 : Int) * 2111938643673 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G029082P08LogY) = N3.frac (87084611879) (2111938643673) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-87084611879) (2111938643673))
  have hInt18 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-87084611879 : Int) * (680017392039451076791379136897699743827033201815318143770740325679914187223847956535926386537296882653936141402977997893969228 : Int) * (1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 : Int) = (-59219050656725381278585876789874190319054912488133658787181642818329383780414539787838410691315429783714636345729201481372789615149259412 : Int) * 2111938643673 * 679631810656706759273368475873104489285067738597637141163932870060964396479420448264439549032236076661717502850178408767874865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0) = N3.frac (-59219050656725381278585876789874190319054912488133658787181642818329383780414539787838410691315429783714636345729201481372789615149259412) (1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-59219050656725381278585876789874190319054912488133658787181642818329383780414539787838410691315429783714636345729201481372789615149259412 : Int) * (1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 : Int) = (-118438101313450762557171753579748380638109824976267317574363285636658767560829079575676821382630859567429272691458402962745579230298518824 : Int) * 1 * 1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) = N3.frac (-118438101313450762557171753579748380638109824976267317574363285636658767560829079575676821382630859567429272691458402962745579230298518824) (1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16628644901686878561789123174963787234132037683309109841469350122909279807171326833039392170876348888158569849731196248228591433589315546705375418389140287603833 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (87084611879 : Int) * (190237901776527021569303996795624889900076433735643841439185943600982415683595618829557968396463700538068429910011551944576001287841 : Int) * (16628644901686878561789123174963787234132037683309109841469350122909279807171326833039392170876348888158569849731196248228591433589315546705375418389140287603833 : Int) = (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239 : Int) * 2111938643673 * 7873640151196342658158362305236350279096613861938359689545599195632072890912551846069537910563034228428409799213507005921999798648416360368188597921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) = N3.frac (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239) (16628644901686878561789123174963787234132037683309109841469350122909279807171326833039392170876348888158569849731196248228591433589315546705375418389140287603833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2111938643673 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-87084611879 : Int) * (-87084611879 : Int) * (4460284834639350862930929 : Int) = (7583729626116067910641 : Int) * 2111938643673 * 2111938643673 := by decide +kernel
  have hBridge37 : (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) = N3.frac (7583729626116067910641) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G029082P08LogY ^ 2) = (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogY) := pow_two q11EdgeS005G029082P08LogY
  have hBridge39 : (q11EdgeS005G029082P08LogY ^ 2) = N3.frac (7583729626116067910641) (4460284834639350862930929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4460284834639350862930929 - (7583729626116067910641 : Int) * 1) * (4460284834639350862930929 : Int) = (4452701105013234795020288 : Int) * 1 * 4460284834639350862930929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2)) = N3.frac (4452701105013234795020288) (4460284834639350862930929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16628644901686878561789123174963787234132037683309109841469350122909279807171326833039392170876348888158569849731196248228591433589315546705375418389140287603833 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4460284834639350862930929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (16600371562279557180293910712062478543879151067610468694447069526003066479093094003087114107294745697169729636826536700150151261999240911871188789380480841547776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4452701105013234795020288 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239 : Int) * 4460284834639350862930929 * (16600371562279557180293910712062478543879151067610468694447069526003066479093094003087114107294745697169729636826536700150151261999240911871188789380480841547776 : Int) = (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239 : Int) * 16628644901686878561789123174963787234132037683309109841469350122909279807171326833039392170876348888158569849731196248228591433589315546705375418389140287603833 * (4452701105013234795020288 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))) = N3.frac (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239) (16600371562279557180293910712062478543879151067610468694447069526003066479093094003087114107294745697169729636826536700150151261999240911871188789380480841547776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16600371562279557180293910712062478543879151067610468694447069526003066479093094003087114107294745697169729636826536700150151261999240911871188789380480841547776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8300185781139778590146955356031239271939575533805234347223534763001533239546547001543557053647372848584864818413268350075075630999620455935594394690240420773888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239 : Int) * (8300185781139778590146955356031239271939575533805234347223534763001533239546547001543557053647372848584864818413268350075075630999620455935594394690240420773888 : Int) = (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239 : Int) * 1 * 16600371562279557180293910712062478543879151067610468694447069526003066479093094003087114107294745697169729636826536700150151261999240911871188789380480841547776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2)))) = N3.frac (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239) (8300185781139778590146955356031239271939575533805234347223534763001533239546547001543557053647372848584864818413268350075075630999620455935594394690240420773888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G029082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G029082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G029082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G029082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((506213507949 : Int) * 1099511627776 - (1012427015897 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G029082P08LogUp - q11EdgeS005G029082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1012427015897 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1012427015897 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1012427015897 : Int) = (1 : Int) * 1099511627776 * (1012427015897 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P08LogUp - q11EdgeS005G029082P08LogDown) / q11EdgeS005G029082P08LogDown) = N3.frac (1) (1012427015897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8300185781139778590146955356031239271939575533805234347223534763001533239546547001543557053647372848584864818413268350075075630999620455935594394690240420773888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (290506502339892250655143437461093374517885143683183202152823716705053663384129145054024496877658049700470268644464392252627647084986715957745803814158414727086080 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-118438101313450762557171753579748380638109824976267317574363285636658767560829079575676821382630859567429272691458402962745579230298518824 : Int) * 8300185781139778590146955356031239271939575533805234347223534763001533239546547001543557053647372848584864818413268350075075630999620455935594394690240420773888 - (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239 : Int) * 1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145) * (290506502339892250655143437461093374517885143683183202152823716705053663384129145054024496877658049700470268644464392252627647084986715957745803814158414727086080 : Int) = (-23971339299730530843241735186574420811629529833826561487081310512795948401598823032381709118561157484703261758361840462066001623843067899088595948696843887027061 : Int) * 1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 * 8300185781139778590146955356031239271939575533805234347223534763001533239546547001543557053647372848584864818413268350075075630999620455935594394690240420773888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))))) = N3.frac (-23971339299730530843241735186574420811629529833826561487081310512795948401598823032381709118561157484703261758361840462066001623843067899088595948696843887027061) (290506502339892250655143437461093374517885143683183202152823716705053663384129145054024496877658049700470268644464392252627647084986715957745803814158414727086080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G029082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (290506502339892250655143437461093374517885143683183202152823716705053663384129145054024496877658049700470268644464392252627647084986715957745803814158414727086080 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (27704859003056740823282569643124902202404512756651230063707706137185446108258165841486406028524212808653857101866187310469402988909408183836536771217195008000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-23971339299730530843241735186574420811629529833826561487081310512795948401598823032381709118561157484703261758361840462066001623843067899088595948696843887027061 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 290506502339892250655143437461093374517885143683183202152823716705053663384129145054024496877658049700470268644464392252627647084986715957745803814158414727086080) * (27704859003056740823282569643124902202404512756651230063707706137185446108258165841486406028524212808653857101866187310469402988909408183836536771217195008000000000000000000000 : Int) = (16917459843778318170794057062208521318797620350610022400728788271655142468685796345600307082888579059098771730446020544508974726418222435262248218938347908866447188288385837211 : Int) * 290506502339892250655143437461093374517885143683183202152823716705053663384129145054024496877658049700470268644464392252627647084986715957745803814158414727086080 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))))) + ((q11EdgeS005G029082P08LogK : Rat) * L2.lo)) = N3.frac (16917459843778318170794057062208521318797620350610022400728788271655142468685796345600307082888579059098771730446020544508974726418222435262248218938347908866447188288385837211) (27704859003056740823282569643124902202404512756651230063707706137185446108258165841486406028524212808653857101866187310469402988909408183836536771217195008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8300185781139778590146955356031239271939575533805234347223534763001533239546547001543557053647372848584864818413268350075075630999620455935594394690240420773888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-118438101313450762557171753579748380638109824976267317574363285636658767560829079575676821382630859567429272691458402962745579230298518824 : Int) * 8300185781139778590146955356031239271939575533805234347223534763001533239546547001543557053647372848584864818413268350075075630999620455935594394690240420773888 + (16566793840884180265918700061110453222220263324303006019908124680203937312909766932956879930937789357469772683056270897499848791369437646863239 : Int) * 1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145) * (96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360 : Int) = (-7990446433243509894522055441560600732440175185364945310554292603861842336010031806035365738292490725907222197572195146393971269968035024699726850945402868866777 : Int) * 1435340684395350420600689133965399519560513321305823094992365622142975296323090237764702128020640439499286512612090300339295013482687979145 * 8300185781139778590146955356031239271939575533805234347223534763001533239546547001543557053647372848584864818413268350075075630999620455935594394690240420773888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))))) = N3.frac (-7990446433243509894522055441560600732440175185364945310554292603861842336010031806035365738292490725907222197572195146393971269968035024699726850945402868866777) (96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1012427015897 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7990446433243509894522055441560600732440175185364945310554292603861842336010031806035365738292490725907222197572195146393971269968035024699726850945402868866777 : Int) * 1012427015897 + (1 : Int) * 96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360) * (96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360 : Int) = (-7990446433147862999230379706816322553446620509279239349703195776402293839070918732249671381023448149879601257538263476098654799678098116495446237203243663367897 : Int) * 96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360 * 1012427015897 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))))) + ((q11EdgeS005G029082P08LogUp - q11EdgeS005G029082P08LogDown) / q11EdgeS005G029082P08LogDown)) = N3.frac (-7990446433147862999230379706816322553446620509279239349703195776402293839070918732249671381023448149879601257538263476098654799678098116495446237203243663367897) (96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G029082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9234953001018913607760856547708300734134837585550410021235902045728482036086055280495468676174737602884619033955395770156467662969802727945512257072398336000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7990446433147862999230379706816322553446620509279239349703195776402293839070918732249671381023448149879601257538263476098654799678098116495446237203243663367897 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360) * (9234953001018913607760856547708300734134837585550410021235902045728482036086055280495468676174737602884619033955395770156467662969802727945512257072398336000000000000000000000 : Int) = (5639153281268561025887381056120839751743957116160789658265288900841486510562441076951968658331066415623156838190281310661981402102800306467385507214453079915255008471202312823 : Int) * 96835500779964083551714479153697791505961714561061067384274572235017887794709715018008165625886016566823422881488130750875882361662238652581934604719471575695360 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))))) + ((q11EdgeS005G029082P08LogUp - q11EdgeS005G029082P08LogDown) / q11EdgeS005G029082P08LogDown)) + ((q11EdgeS005G029082P08LogK : Rat) * L2.hi)) = N3.frac (5639153281268561025887381056120839751743957116160789658265288900841486510562441076951968658331066415623156838190281310661981402102800306467385507214453079915255008471202312823) (9234953001018913607760856547708300734134837585550410021235902045728482036086055280495468676174737602884619033955395770156467662969802727945512257072398336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27704859003056740823282569643124902202404512756651230063707706137185446108258165841486406028524212808653857101866187310469402988909408183836536771217195008000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (671396443801 : Int) * 27704859003056740823282569643124902202404512756651230063707706137185446108258165841486406028524212808653857101866187310469402988909408183836536771217195008000000000000000000000 ≤ (16917459843778318170794057062208521318797620350610022400728788271655142468685796345600307082888579059098771730446020544508974726418222435262248218938347908866447188288385837211 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (16917459843778318170794057062208521318797620350610022400728788271655142468685796345600307082888579059098771730446020544508974726418222435262248218938347908866447188288385837211 : Int) * 1099511627776 < ((671396443801 : Int)+1) * 27704859003056740823282569643124902202404512756651230063707706137185446108258165841486406028524212808653857101866187310469402988909408183836536771217195008000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))))) + ((q11EdgeS005G029082P08LogK : Rat) * L2.lo))) = N3.frac (671396443801) 1099511627776 := root129_rdn_cert (671396443801 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9234953001018913607760856547708300734134837585550410021235902045728482036086055280495468676174737602884619033955395770156467662969802727945512257072398336000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((671396443803 : Int)-1) * 9234953001018913607760856547708300734134837585550410021235902045728482036086055280495468676174737602884619033955395770156467662969802727945512257072398336000000000000000000000 < (5639153281268561025887381056120839751743957116160789658265288900841486510562441076951968658331066415623156838190281310661981402102800306467385507214453079915255008471202312823 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (5639153281268561025887381056120839751743957116160789658265288900841486510562441076951968658331066415623156838190281310661981402102800306467385507214453079915255008471202312823 : Int) * 1099511627776 ≤ (671396443803 : Int) * 9234953001018913607760856547708300734134837585550410021235902045728482036086055280495468676174737602884619033955395770156467662969802727945512257072398336000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))))) + ((q11EdgeS005G029082P08LogUp - q11EdgeS005G029082P08LogDown) / q11EdgeS005G029082P08LogDown)) + ((q11EdgeS005G029082P08LogK : Rat) * L2.hi))) = N3.frac (671396443803) 1099511627776 := root129_rup_cert (671396443803 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G029082P08LogPositive.lo = N3.frac (671396443801) (1099511627776) := by simp only [q11EdgeS005G029082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G029082P08LogPositive.hi = N3.frac (671396443803) (1099511627776) := by simp only [q11EdgeS005G029082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (671396443801 : Int) * 1099511627776 = (671396443801 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))))) + ((q11EdgeS005G029082P08LogK : Rat) * L2.lo))) = q11EdgeS005G029082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (671396443803 : Int) * 1099511627776 = (671396443803 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G029082P08LogY * q11EdgeS005G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P08LogY) * q11EdgeS005G029082P08LogP6) / ((1 : Rat) - (q11EdgeS005G029082P08LogY ^ 2))))) + ((q11EdgeS005G029082P08LogUp - q11EdgeS005G029082P08LogDown) / q11EdgeS005G029082P08LogDown)) + ((q11EdgeS005G029082P08LogK : Rat) * L2.hi))) = q11EdgeS005G029082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G029082P08LogValue : QI := ⟨((671396443801 : Rat) / 1099511627776), ((671396443803 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P08LogValue_exact : logI q11EdgeS005G029082P08LogArgument = q11EdgeS005G029082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082P08LogArgument q11EdgeS005G029082P08LogK q11EdgeS005G029082P08LogPositive q11EdgeS005G029082P08LogValue q11EdgeS005G029082P08LogK_exact q11EdgeS005G029082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P08LogArgument = N3.frac (6819752738736269719619379708721173121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (6819752738736269719619379708721173121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P08LogPositive.lo = N3.frac (671396443801) (1099511627776) := by simp only [q11EdgeS005G029082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082P08LogPositive.hi = N3.frac (671396443803) (1099511627776) := by simp only [q11EdgeS005G029082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082P08LogValue.lo = N3.frac (671396443801) (1099511627776) := by simp only [q11EdgeS005G029082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082P08LogValue.hi = N3.frac (671396443803) (1099511627776) := by simp only [q11EdgeS005G029082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (671396443801 : Int) * 1099511627776 = (671396443801 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P08LogPositive.lo = q11EdgeS005G029082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (671396443803 : Int) * 1099511627776 = (671396443803 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082P08LogPositive.hi = q11EdgeS005G029082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082P08AtanMagnitude : Rat := ((2374920362490503489 : Rat) / 1086050648250000000)
def q11EdgeS005G029082P08AtanReduced : Rat := ((1086050648250000000 : Rat) / 2374920362490503489)
def q11EdgeS005G029082P08AtanRatio : Rat := ((-202819065990503489 : Rat) / 5835891373231006978)
def q11EdgeS005G029082P08AtanDown : Rat := ((-19106071989 : Rat) / 549755813888)
def q11EdgeS005G029082P08AtanUp : Rat := ((-38212143977 : Rat) / 1099511627776)
def q11EdgeS005G029082P08AtanIndex : Nat := 2
theorem q11EdgeS005G029082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082P08AtanArgument = q11EdgeS005G029082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082P08AtanArgument = N3.frac (-2374920362490503489) (1086050648250000000) := by simp only [q11EdgeS005G029082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2374920362490503489 : Int) * 1 < (0 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082P08AtanArgument) = N3.frac (2374920362490503489) (1086050648250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2374920362490503489) (1086050648250000000))
  have hBridge8 : q11EdgeS005G029082P08AtanMagnitude = N3.frac (2374920362490503489) (1086050648250000000) := by simp only [q11EdgeS005G029082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2374920362490503489 : Int) * 1086050648250000000 = (2374920362490503489 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082P08AtanArgument) = q11EdgeS005G029082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082P08AtanMagnitude = q11EdgeS005G029082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G029082P08AtanMagnitude = N3.frac (2374920362490503489) (1086050648250000000) := by simp only [q11EdgeS005G029082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1086050648250000000 < (2374920362490503489 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1086050648250000000 * (2374920362490503489 : Int) = (1086050648250000000 : Int) * 1 * (2374920362490503489 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G029082P08AtanMagnitude) = N3.frac (1086050648250000000) (2374920362490503489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G029082P08AtanReduced = N3.frac (1086050648250000000) (2374920362490503489) := by simp only [q11EdgeS005G029082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1086050648250000000 : Int) * 2374920362490503489 = (1086050648250000000 : Int) * 2374920362490503489 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G029082P08AtanMagnitude) = q11EdgeS005G029082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G029082P08AtanIndex_exact : atIdx q11EdgeS005G029082P08AtanReduced = q11EdgeS005G029082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G029082P08AtanReduced = N3.frac (1086050648250000000) (2374920362490503489) := by simp only [q11EdgeS005G029082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2374920362490503489 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2374920362490503489 ≤ (1086050648250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2374920362490503489 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2374920362490503489 ≤ (1086050648250000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2374920362490503489 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1086050648250000000 : Int) * 8 < (5 : Int) * 2374920362490503489 := by decide +kernel
  have hBridge37 : q11EdgeS005G029082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G029082P08AtanIndex]
theorem q11EdgeS005G029082P08AtanRatio_exact : (q11EdgeS005G029082P08AtanReduced - (q11EdgeS005G029082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082P08AtanReduced * ((q11EdgeS005G029082P08AtanIndex : Rat) / 4)) = q11EdgeS005G029082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G029082P08AtanReduced = N3.frac (1086050648250000000) (2374920362490503489) := by simp only [q11EdgeS005G029082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G029082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G029082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4749840724981006978 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1086050648250000000 : Int) * 2 - (1 : Int) * 2374920362490503489) * (4749840724981006978 : Int) = (-202819065990503489 : Int) * 2374920362490503489 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P08AtanReduced - ((q11EdgeS005G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-202819065990503489) (4749840724981006978) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1086050648250000000 : Int) * (1 : Int) * (2374920362490503489 : Int) = (543025324125000000 : Int) * 2374920362490503489 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P08AtanReduced * ((q11EdgeS005G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (543025324125000000) (2374920362490503489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2374920362490503489 + (543025324125000000 : Int) * 1) * (2374920362490503489 : Int) = (2917945686615503489 : Int) * 1 * 2374920362490503489 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082P08AtanReduced * ((q11EdgeS005G029082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2917945686615503489) (2374920362490503489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4749840724981006978 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2374920362490503489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5835891373231006978 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2917945686615503489 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-202819065990503489 : Int) * 2374920362490503489 * (5835891373231006978 : Int) = (-202819065990503489 : Int) * 4749840724981006978 * (2917945686615503489 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082P08AtanReduced - ((q11EdgeS005G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P08AtanReduced * ((q11EdgeS005G029082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-202819065990503489) (5835891373231006978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082P08AtanRatio = N3.frac (-202819065990503489) (5835891373231006978) := by simp only [q11EdgeS005G029082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5835891373231006978 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5835891373231006978 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-202819065990503489 : Int) * 5835891373231006978 = (-202819065990503489 : Int) * 5835891373231006978 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082P08AtanReduced - ((q11EdgeS005G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P08AtanReduced * ((q11EdgeS005G029082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082P08AtanDown_exact : rdn q11EdgeS005G029082P08AtanRatio = q11EdgeS005G029082P08AtanDown := by
  have hBridge1 : q11EdgeS005G029082P08AtanRatio = N3.frac (-202819065990503489) (5835891373231006978) := by simp only [q11EdgeS005G029082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5835891373231006978 : Nat) := by decide +kernel
  have hInt3 : (-38212143978 : Int) * 5835891373231006978 ≤ (-202819065990503489 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-202819065990503489 : Int) * 1099511627776 < ((-38212143978 : Int)+1) * 5835891373231006978 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082P08AtanRatio) = N3.frac (-38212143978) 1099511627776 := root129_rdn_cert (-38212143978 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-38212143978 : Int) * 549755813888 = (-19106071989 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082P08AtanRatio) = q11EdgeS005G029082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082P08AtanUp_exact : rup q11EdgeS005G029082P08AtanRatio = q11EdgeS005G029082P08AtanUp := by
  have hBridge1 : q11EdgeS005G029082P08AtanRatio = N3.frac (-202819065990503489) (5835891373231006978) := by simp only [q11EdgeS005G029082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5835891373231006978 : Nat) := by decide +kernel
  have hInt3 : ((-38212143977 : Int)-1) * 5835891373231006978 < (-202819065990503489 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-202819065990503489 : Int) * 1099511627776 ≤ (-38212143977 : Int) * 5835891373231006978 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082P08AtanRatio) = N3.frac (-38212143977) 1099511627776 := root129_rup_cert (-38212143977 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P08AtanUp = N3.frac (-38212143977) (1099511627776) := by simp only [q11EdgeS005G029082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-38212143977 : Int) * 1099511627776 = (-38212143977 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082P08AtanRatio) = q11EdgeS005G029082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082P08AtanH0 : Rat := ((970474837958991566748918156126903579011639343549889353681688241199256822199243779605200783896553895530512659194130000853 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G029082P08AtanH1 : Rat := ((3209998309017513192454945173931877710472408800932744430971132402585864879852126600157858383831241 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G029082P08AtanH2 : Rat := ((2123905657169484740012664001181995880217748455892202023225384748681719013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G029082P08AtanH3 : Rat := ((1003839398215611868148735418914008377035112455511 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G029082P08AtanH4 : Rat := ((3321260626058590576696895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G029082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P08AtanP1 : Rat := ((365041986848850416121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G029082P08AtanP2 : Rat := ((133255652162556280156019541560794856686641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G029082P08AtanP3 : Rat := ((48643908024258855133586895251681136880365178226997772151739561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G029082P08AtanP4 : Rat := ((17757068833268190224194635689011945123248321130931566896271890589752217908867862881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G029082P08AtanP5 : Rat := ((6482075687508018298274738302663599612227369082009979233112844821132803644024445947881075528540819904601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G029082P08AtanP6 : Rat := ((2366229787872555035195549337649183396954682466770856176003490482718540200531400969197696400709863820666784565541078372472721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G029082P08AtanH6_exact : hsum (-q11EdgeS005G029082P08AtanDown ^ 2) 6 0 = q11EdgeS005G029082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge8 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (-365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082P08AtanH5_exact : hsum (-q11EdgeS005G029082P08AtanDown ^ 2) 5 1 = q11EdgeS005G029082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge8 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (-365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-365041986848850416121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH6)) = q11EdgeS005G029082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P08AtanDown ^ 2) 5 0 q11EdgeS005G029082P08AtanH6 q11EdgeS005G029082P08AtanH5 q11EdgeS005G029082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f14783b28f37c61d : q11EdgeS005G029082P08AtanH4 = N3.frac (3321260626058590576696895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanH4_exact : hsum (-q11EdgeS005G029082P08AtanDown ^ 2) 4 2 = q11EdgeS005G029082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge8 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (-365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P08AtanH4 = N3.frac (3321260626058590576696895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f14783b28f37c61d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-365041986848850416121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-365041986848850416121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH5) = N3.frac (-365041986848850416121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-365041986848850416121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321260626058590576696895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH5)) = N3.frac (3321260626058590576696895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321260626058590576696895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321260626058590576696895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH5)) = q11EdgeS005G029082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P08AtanDown ^ 2) 4 1 q11EdgeS005G029082P08AtanH5 q11EdgeS005G029082P08AtanH4 q11EdgeS005G029082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_63359c3e6675d4e0 : q11EdgeS005G029082P08AtanH3 = N3.frac (1003839398215611868148735418914008377035112455511) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanH3_exact : hsum (-q11EdgeS005G029082P08AtanDown ^ 2) 3 3 = q11EdgeS005G029082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge8 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (-365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P08AtanH3 = N3.frac (1003839398215611868148735418914008377035112455511) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63359c3e6675d4e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P08AtanH4 = N3.frac (3321260626058590576696895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f14783b28f37c61d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-365041986848850416121 : Int) * (3321260626058590576696895 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-134711064197698302328271939776599854048738255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH4) = N3.frac (-134711064197698302328271939776599854048738255) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-134711064197698302328271939776599854048738255 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003839398215611868148735418914008377035112455511 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH4)) = N3.frac (1003839398215611868148735418914008377035112455511) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003839398215611868148735418914008377035112455511 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003839398215611868148735418914008377035112455511 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH4)) = q11EdgeS005G029082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P08AtanDown ^ 2) 3 2 q11EdgeS005G029082P08AtanH4 q11EdgeS005G029082P08AtanH3 q11EdgeS005G029082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8d01766d70e5f276 : q11EdgeS005G029082P08AtanH2 = N3.frac (2123905657169484740012664001181995880217748455892202023225384748681719013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanH2_exact : hsum (-q11EdgeS005G029082P08AtanDown ^ 2) 2 4 = q11EdgeS005G029082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge8 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (-365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P08AtanH2 = N3.frac (2123905657169484740012664001181995880217748455892202023225384748681719013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d01766d70e5f276
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P08AtanH3 = N3.frac (1003839398215611868148735418914008377035112455511) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63359c3e6675d4e0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-365041986848850416121 : Int) * (1003839398215611868148735418914008377035112455511 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-366443528401781303448160879865591827438621507255407152934542449692831 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH3) = N3.frac (-366443528401781303448160879865591827438621507255407152934542449692831) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-366443528401781303448160879865591827438621507255407152934542449692831 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123905657169484740012664001181995880217748455892202023225384748681719013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH3)) = N3.frac (2123905657169484740012664001181995880217748455892202023225384748681719013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123905657169484740012664001181995880217748455892202023225384748681719013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123905657169484740012664001181995880217748455892202023225384748681719013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH3)) = q11EdgeS005G029082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P08AtanDown ^ 2) 2 3 q11EdgeS005G029082P08AtanH3 q11EdgeS005G029082P08AtanH2 q11EdgeS005G029082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dd9886d6e982c891 : q11EdgeS005G029082P08AtanH1 = N3.frac (3209998309017513192454945173931877710472408800932744430971132402585864879852126600157858383831241) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanH1_exact : hsum (-q11EdgeS005G029082P08AtanDown ^ 2) 1 5 = q11EdgeS005G029082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge8 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (-365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P08AtanH1 = N3.frac (3209998309017513192454945173931877710472408800932744430971132402585864879852126600157858383831241) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd9886d6e982c891
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P08AtanH2 = N3.frac (2123905657169484740012664001181995880217748455892202023225384748681719013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d01766d70e5f276
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-365041986848850416121 : Int) * (2123905657169484740012664001181995880217748455892202023225384748681719013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-775314740972662048980979620725091459771599047563466277345213476006751540888284008370647408573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH2) = N3.frac (-775314740972662048980979620725091459771599047563466277345213476006751540888284008370647408573) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-775314740972662048980979620725091459771599047563466277345213476006751540888284008370647408573 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209998309017513192454945173931877710472408800932744430971132402585864879852126600157858383831241 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH2)) = N3.frac (3209998309017513192454945173931877710472408800932744430971132402585864879852126600157858383831241) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209998309017513192454945173931877710472408800932744430971132402585864879852126600157858383831241 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209998309017513192454945173931877710472408800932744430971132402585864879852126600157858383831241 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH2)) = q11EdgeS005G029082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P08AtanDown ^ 2) 1 4 q11EdgeS005G029082P08AtanH2 q11EdgeS005G029082P08AtanH1 q11EdgeS005G029082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dae065927bb0a09e : q11EdgeS005G029082P08AtanH0 = N3.frac (970474837958991566748918156126903579011639343549889353681688241199256822199243779605200783896553895530512659194130000853) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanH0_exact : hsum (-q11EdgeS005G029082P08AtanDown ^ 2) 0 6 = q11EdgeS005G029082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge8 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (-365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P08AtanH0 = N3.frac (970474837958991566748918156126903579011639343549889353681688241199256822199243779605200783896553895530512659194130000853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dae065927bb0a09e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P08AtanH1 = N3.frac (3209998309017513192454945173931877710472408800932744430971132402585864879852126600157858383831241) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd9886d6e982c891
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-365041986848850416121 : Int) * (3209998309017513192454945173931877710472408800932744430971132402585864879852126600157858383831241 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-390594720168401041637391940635065145525432074379252216557708281357762250447489860046736623810425858962654487029945387 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH1) = N3.frac (-390594720168401041637391940635065145525432074379252216557708281357762250447489860046736623810425858962654487029945387) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-390594720168401041637391940635065145525432074379252216557708281357762250447489860046736623810425858962654487029945387 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970474837958991566748918156126903579011639343549889353681688241199256822199243779605200783896553895530512659194130000853 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH1)) = N3.frac (970474837958991566748918156126903579011639343549889353681688241199256822199243779605200783896553895530512659194130000853) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970474837958991566748918156126903579011639343549889353681688241199256822199243779605200783896553895530512659194130000853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970474837958991566748918156126903579011639343549889353681688241199256822199243779605200783896553895530512659194130000853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P08AtanDown ^ 2)) * q11EdgeS005G029082P08AtanH1)) = q11EdgeS005G029082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P08AtanDown ^ 2) 0 5 q11EdgeS005G029082P08AtanH1 q11EdgeS005G029082P08AtanH0 q11EdgeS005G029082P08AtanH1_exact hBridge33
theorem q11EdgeS005G029082P08AtanP0_exact : (q11EdgeS005G029082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G029082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d4641d909358bc3 : q11EdgeS005G029082P08AtanP1 = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanP1_exact : (q11EdgeS005G029082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G029082P08AtanP1 = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d4641d909358bc3
  have hBridge2 : q11EdgeS005G029082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge10 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (365041986848850416121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P08AtanP0 * (q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (365041986848850416121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (365041986848850416121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P08AtanP0 * (q11EdgeS005G029082P08AtanDown ^ 2)) = q11EdgeS005G029082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08AtanDown ^ 2) 0 q11EdgeS005G029082P08AtanP0 q11EdgeS005G029082P08AtanP1 q11EdgeS005G029082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_240b819438627820 : q11EdgeS005G029082P08AtanP2 = N3.frac (133255652162556280156019541560794856686641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanP2_exact : (q11EdgeS005G029082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G029082P08AtanP2 = N3.frac (133255652162556280156019541560794856686641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_240b819438627820
  have hBridge2 : q11EdgeS005G029082P08AtanP1 = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d4641d909358bc3
  have hBridge3 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge10 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (365041986848850416121 : Int) * (365041986848850416121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (133255652162556280156019541560794856686641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P08AtanP1 * (q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (133255652162556280156019541560794856686641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133255652162556280156019541560794856686641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (133255652162556280156019541560794856686641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P08AtanP1 * (q11EdgeS005G029082P08AtanDown ^ 2)) = q11EdgeS005G029082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08AtanDown ^ 2) 1 q11EdgeS005G029082P08AtanP1 q11EdgeS005G029082P08AtanP2 q11EdgeS005G029082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_39acc5f335ed5f53 : q11EdgeS005G029082P08AtanP3 = N3.frac (48643908024258855133586895251681136880365178226997772151739561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanP3_exact : (q11EdgeS005G029082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G029082P08AtanP3 = N3.frac (48643908024258855133586895251681136880365178226997772151739561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39acc5f335ed5f53
  have hBridge2 : q11EdgeS005G029082P08AtanP2 = N3.frac (133255652162556280156019541560794856686641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_240b819438627820
  have hBridge3 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge10 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133255652162556280156019541560794856686641 : Int) * (365041986848850416121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (48643908024258855133586895251681136880365178226997772151739561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P08AtanP2 * (q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (48643908024258855133586895251681136880365178226997772151739561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48643908024258855133586895251681136880365178226997772151739561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (48643908024258855133586895251681136880365178226997772151739561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P08AtanP2 * (q11EdgeS005G029082P08AtanDown ^ 2)) = q11EdgeS005G029082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08AtanDown ^ 2) 2 q11EdgeS005G029082P08AtanP2 q11EdgeS005G029082P08AtanP3 q11EdgeS005G029082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_db3312520f041114 : q11EdgeS005G029082P08AtanP4 = N3.frac (17757068833268190224194635689011945123248321130931566896271890589752217908867862881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanP4_exact : (q11EdgeS005G029082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G029082P08AtanP4 = N3.frac (17757068833268190224194635689011945123248321130931566896271890589752217908867862881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_db3312520f041114
  have hBridge2 : q11EdgeS005G029082P08AtanP3 = N3.frac (48643908024258855133586895251681136880365178226997772151739561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39acc5f335ed5f53
  have hBridge3 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge10 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48643908024258855133586895251681136880365178226997772151739561 : Int) * (365041986848850416121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (17757068833268190224194635689011945123248321130931566896271890589752217908867862881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P08AtanP3 * (q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (17757068833268190224194635689011945123248321130931566896271890589752217908867862881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17757068833268190224194635689011945123248321130931566896271890589752217908867862881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (17757068833268190224194635689011945123248321130931566896271890589752217908867862881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P08AtanP3 * (q11EdgeS005G029082P08AtanDown ^ 2)) = q11EdgeS005G029082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08AtanDown ^ 2) 3 q11EdgeS005G029082P08AtanP3 q11EdgeS005G029082P08AtanP4 q11EdgeS005G029082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5945262dd86b8d2 : q11EdgeS005G029082P08AtanP5 = N3.frac (6482075687508018298274738302663599612227369082009979233112844821132803644024445947881075528540819904601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanP5_exact : (q11EdgeS005G029082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G029082P08AtanP5 = N3.frac (6482075687508018298274738302663599612227369082009979233112844821132803644024445947881075528540819904601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5945262dd86b8d2
  have hBridge2 : q11EdgeS005G029082P08AtanP4 = N3.frac (17757068833268190224194635689011945123248321130931566896271890589752217908867862881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_db3312520f041114
  have hBridge3 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge10 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17757068833268190224194635689011945123248321130931566896271890589752217908867862881 : Int) * (365041986848850416121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6482075687508018298274738302663599612227369082009979233112844821132803644024445947881075528540819904601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P08AtanP4 * (q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (6482075687508018298274738302663599612227369082009979233112844821132803644024445947881075528540819904601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6482075687508018298274738302663599612227369082009979233112844821132803644024445947881075528540819904601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6482075687508018298274738302663599612227369082009979233112844821132803644024445947881075528540819904601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P08AtanP4 * (q11EdgeS005G029082P08AtanDown ^ 2)) = q11EdgeS005G029082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08AtanDown ^ 2) 4 q11EdgeS005G029082P08AtanP4 q11EdgeS005G029082P08AtanP5 q11EdgeS005G029082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8dce01051e779cdd : q11EdgeS005G029082P08AtanP6 = N3.frac (2366229787872555035195549337649183396954682466770856176003490482718540200531400969197696400709863820666784565541078372472721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanP6_exact : (q11EdgeS005G029082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G029082P08AtanP6 = N3.frac (2366229787872555035195549337649183396954682466770856176003490482718540200531400969197696400709863820666784565541078372472721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8dce01051e779cdd
  have hBridge2 : q11EdgeS005G029082P08AtanP5 = N3.frac (6482075687508018298274738302663599612227369082009979233112844821132803644024445947881075528540819904601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5945262dd86b8d2
  have hBridge3 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19106071989 : Int) * (-19106071989 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (365041986848850416121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P08AtanDown ^ 2) = (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanDown) := pow_two q11EdgeS005G029082P08AtanDown
  have hBridge10 : (q11EdgeS005G029082P08AtanDown ^ 2) = N3.frac (365041986848850416121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6482075687508018298274738302663599612227369082009979233112844821132803644024445947881075528540819904601 : Int) * (365041986848850416121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2366229787872555035195549337649183396954682466770856176003490482718540200531400969197696400709863820666784565541078372472721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P08AtanP5 * (q11EdgeS005G029082P08AtanDown ^ 2)) = N3.frac (2366229787872555035195549337649183396954682466770856176003490482718540200531400969197696400709863820666784565541078372472721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2366229787872555035195549337649183396954682466770856176003490482718540200531400969197696400709863820666784565541078372472721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2366229787872555035195549337649183396954682466770856176003490482718540200531400969197696400709863820666784565541078372472721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P08AtanP5 * (q11EdgeS005G029082P08AtanDown ^ 2)) = q11EdgeS005G029082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P08AtanDown ^ 2) 5 q11EdgeS005G029082P08AtanP5 q11EdgeS005G029082P08AtanP6 q11EdgeS005G029082P08AtanP5_exact hBridge19
def q11EdgeS005G029082P08AtanSeries : QI := ⟨((-72851534438253122525651586058405400836957681460559016851090312450182084910199211487811355777561928857380529751407354765320753210250249910182698615320937989 : Rat) / (5005 * 2 ^ 507)), ((-72851534436345853021317488219917508356550643283521015405776199763996570514057659859189410027401143290292477867947232233141030914764595145854121905064180219 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G029082P08AtanShifted : QI := ⟨((85778009389993143865078990427767438908761070130651974818726024778509152424532681292640146161207948830163690671022692304611809656133996951241571154135158230848680717167371 : Rat) / (477313995361328125 * 2 ^ 507)), ((17155601878035007051870762585933631458662848792221048088863273312150243254660490715061061704956766849504579374809087673786605750288176626580633903478137789896193441481777 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G029082P08AtanPositive : QI := ⟨((45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567 : Rat) / (95462799072265625 * 2 ^ 507)), ((228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G029082P08AtanValue : QI := ⟨((-1255519659513 : Rat) / 1099511627776), ((-1255519659511 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e6ce88963eabb32d : q11EdgeS005G029082P08AtanSeries.lo = N3.frac (-72851534438253122525651586058405400836957681460559016851090312450182084910199211487811355777561928857380529751407354765320753210250249910182698615320937989) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9be1f6614dcf935d : q11EdgeS005G029082P08AtanSeries.hi = N3.frac (-72851534436345853021317488219917508356550643283521015405776199763996570514057659859189410027401143290292477867947232233141030914764595145854121905064180219) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanSeries_exact : atser q11EdgeS005G029082P08AtanRatio = q11EdgeS005G029082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082P08AtanRatio q11EdgeS005G029082P08AtanDown q11EdgeS005G029082P08AtanUp q11EdgeS005G029082P08AtanH0 q11EdgeS005G029082P08AtanP6 q11EdgeS005G029082P08AtanSeries
    q11EdgeS005G029082P08AtanDown_exact q11EdgeS005G029082P08AtanUp_exact q11EdgeS005G029082P08AtanH0_exact q11EdgeS005G029082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P08AtanDown = N3.frac (-19106071989) (549755813888) := by simp only [q11EdgeS005G029082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P08AtanUp = N3.frac (-38212143977) (1099511627776) := by simp only [q11EdgeS005G029082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P08AtanH0 = N3.frac (970474837958991566748918156126903579011639343549889353681688241199256822199243779605200783896553895530512659194130000853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dae065927bb0a09e
  have hBridge7 : q11EdgeS005G029082P08AtanP6 = N3.frac (2366229787872555035195549337649183396954682466770856176003490482718540200531400969197696400709863820666784565541078372472721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8dce01051e779cdd
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-19106071989 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-19106071989 : Int) * (970474837958991566748918156126903579011639343549889353681688241199256822199243779605200783896553895530512659194130000853 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-18541962117557602704148728978829761200258130766768888804427017727407796538238124954497416175926790657024360212638870522522049406617 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanH0) = N3.frac (-18541962117557602704148728978829761200258130766768888804427017727407796538238124954497416175926790657024360212638870522522049406617) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G029082P08AtanDown) = N3.frac (19106071989) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19106071989) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19106071989 : Int) * (2366229787872555035195549337649183396954682466770856176003490482718540200531400969197696400709863820666784565541078372472721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (45209356669609235659810594337526566009279726580760078465887943478096789496343442972515559004928848860046171890381932121154763364712069 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G029082P08AtanDown) * q11EdgeS005G029082P08AtanP6) = N3.frac (45209356669609235659810594337526566009279726580760078465887943478096789496343442972515559004928848860046171890381932121154763364712069) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (45209356669609235659810594337526566009279726580760078465887943478096789496343442972515559004928848860046171890381932121154763364712069 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (45209356669609235659810594337526566009279726580760078465887943478096789496343442972515559004928848860046171890381932121154763364712069 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G029082P08AtanDown) * q11EdgeS005G029082P08AtanP6) / (13 : Rat)) = N3.frac (45209356669609235659810594337526566009279726580760078465887943478096789496343442972515559004928848860046171890381932121154763364712069) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-18541962117557602704148728978829761200258130766768888804427017727407796538238124954497416175926790657024360212638870522522049406617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (45209356669609235659810594337526566009279726580760078465887943478096789496343442972515559004928848860046171890381932121154763364712069 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-72851534438253122525651586058405400836957681460559016851090312450182084910199211487811355777561928857380529751407354765320753210250249910182698615320937989 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanH0) - (((-q11EdgeS005G029082P08AtanDown) * q11EdgeS005G029082P08AtanP6) / (13 : Rat))) = N3.frac (-72851534438253122525651586058405400836957681460559016851090312450182084910199211487811355777561928857380529751407354765320753210250249910182698615320937989) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-18541962117557602704148728978829761200258130766768888804427017727407796538238124954497416175926790657024360212638870522522049406617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (45209356669609235659810594337526566009279726580760078465887943478096789496343442972515559004928848860046171890381932121154763364712069 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-72851534438253122490840381422806289378903523820663561023944922982996824491465495009676827865377477768543549317612141143085200854656162176893530824492644859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanH0) + (((-q11EdgeS005G029082P08AtanDown) * q11EdgeS005G029082P08AtanP6) / (13 : Rat))) = N3.frac (-72851534438253122490840381422806289378903523820663561023944922982996824491465495009676827865377477768543549317612141143085200854656162176893530824492644859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-38212143977 : Int) * 549755813888 - (-19106071989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G029082P08AtanUp - q11EdgeS005G029082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-72851534438253122490840381422806289378903523820663561023944922982996824491465495009676827865377477768543549317612141143085200854656162176893530824492644859 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-72851534436345853021317488219917508356550643283521015405776199763996570514057659859189410027401143290292477867947232233141030914764595145854121905064180219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanH0) + (((-q11EdgeS005G029082P08AtanDown) * q11EdgeS005G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P08AtanUp - q11EdgeS005G029082P08AtanDown)) = N3.frac (-72851534436345853021317488219917508356550643283521015405776199763996570514057659859189410027401143290292477867947232233141030914764595145854121905064180219) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G029082P08AtanSeries.lo = N3.frac (-72851534438253122525651586058405400836957681460559016851090312450182084910199211487811355777561928857380529751407354765320753210250249910182698615320937989) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6ce88963eabb32d
  have hBridge53 : q11EdgeS005G029082P08AtanSeries.hi = N3.frac (-72851534436345853021317488219917508356550643283521015405776199763996570514057659859189410027401143290292477867947232233141030914764595145854121905064180219) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9be1f6614dcf935d
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-72851534438253122525651586058405400836957681460559016851090312450182084910199211487811355777561928857380529751407354765320753210250249910182698615320937989 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-72851534438253122525651586058405400836957681460559016851090312450182084910199211487811355777561928857380529751407354765320753210250249910182698615320937989 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanH0) - (((-q11EdgeS005G029082P08AtanDown) * q11EdgeS005G029082P08AtanP6) / (13 : Rat))) = q11EdgeS005G029082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-72851534436345853021317488219917508356550643283521015405776199763996570514057659859189410027401143290292477867947232233141030914764595145854121905064180219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-72851534436345853021317488219917508356550643283521015405776199763996570514057659859189410027401143290292477867947232233141030914764595145854121905064180219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G029082P08AtanDown * q11EdgeS005G029082P08AtanH0) + (((-q11EdgeS005G029082P08AtanDown) * q11EdgeS005G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P08AtanUp - q11EdgeS005G029082P08AtanDown)) = q11EdgeS005G029082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_730e5d30e5e78274 : q11EdgeS005G029082P08AtanShifted.lo = N3.frac (85778009389993143865078990427767438908761070130651974818726024778509152424532681292640146161207948830163690671022692304611809656133996951241571154135158230848680717167371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cb271d35c275d8c : q11EdgeS005G029082P08AtanShifted.hi = N3.frac (17155601878035007051870762585933631458662848792221048088863273312150243254660490715061061704956766849504579374809087673786605750288176626580633903478137789896193441481777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanShifted_exact : atanS q11EdgeS005G029082P08AtanReduced = q11EdgeS005G029082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082P08AtanReduced q11EdgeS005G029082P08AtanRatio q11EdgeS005G029082P08AtanIndex q11EdgeS005G029082P08AtanSeries q11EdgeS005G029082P08AtanShifted
    q11EdgeS005G029082P08AtanIndex_exact q11EdgeS005G029082P08AtanRatio_exact q11EdgeS005G029082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P08AtanSeries.lo = N3.frac (-72851534438253122525651586058405400836957681460559016851090312450182084910199211487811355777561928857380529751407354765320753210250249910182698615320937989) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6ce88963eabb32d
  have hBridge9 : q11EdgeS005G029082P08AtanSeries.hi = N3.frac (-72851534436345853021317488219917508356550643283521015405776199763996570514057659859189410027401143290292477867947232233141030914764595145854121905064180219) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9be1f6614dcf935d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-72851534438253122525651586058405400836957681460559016851090312450182084910199211487811355777561928857380529751407354765320753210250249910182698615320937989 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (85778009389993143865078990427767438908761070130651974818726024778509152424532681292640146161207948830163690671022692304611809656133996951241571154135158230848680717167371 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G029082P08AtanSeries.lo) = N3.frac (85778009389993143865078990427767438908761070130651974818726024778509152424532681292640146161207948830163690671022692304611809656133996951241571154135158230848680717167371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-72851534436345853021317488219917508356550643283521015405776199763996570514057659859189410027401143290292477867947232233141030914764595145854121905064180219 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (17155601878035007051870762585933631458662848792221048088863273312150243254660490715061061704956766849504579374809087673786605750288176626580633903478137789896193441481777 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G029082P08AtanSeries.hi) = N3.frac (17155601878035007051870762585933631458662848792221048088863273312150243254660490715061061704956766849504579374809087673786605750288176626580633903478137789896193441481777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082P08AtanShifted.lo = N3.frac (85778009389993143865078990427767438908761070130651974818726024778509152424532681292640146161207948830163690671022692304611809656133996951241571154135158230848680717167371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_730e5d30e5e78274
  have hBridge21 : q11EdgeS005G029082P08AtanShifted.hi = N3.frac (17155601878035007051870762585933631458662848792221048088863273312150243254660490715061061704956766849504579374809087673786605750288176626580633903478137789896193441481777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4cb271d35c275d8c
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (85778009389993143865078990427767438908761070130651974818726024778509152424532681292640146161207948830163690671022692304611809656133996951241571154135158230848680717167371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (85778009389993143865078990427767438908761070130651974818726024778509152424532681292640146161207948830163690671022692304611809656133996951241571154135158230848680717167371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G029082P08AtanSeries.lo) = q11EdgeS005G029082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (17155601878035007051870762585933631458662848792221048088863273312150243254660490715061061704956766849504579374809087673786605750288176626580633903478137789896193441481777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (17155601878035007051870762585933631458662848792221048088863273312150243254660490715061061704956766849504579374809087673786605750288176626580633903478137789896193441481777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G029082P08AtanSeries.hi) = q11EdgeS005G029082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3a92692b720f7f30 : q11EdgeS005G029082P08AtanPositive.lo = N3.frac (45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5399c1c31fcce36 : q11EdgeS005G029082P08AtanPositive.hi = N3.frac (228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P08AtanPositive_exact : atanP q11EdgeS005G029082P08AtanMagnitude = q11EdgeS005G029082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082P08AtanMagnitude q11EdgeS005G029082P08AtanReduced q11EdgeS005G029082P08AtanShifted q11EdgeS005G029082P08AtanPositive
    q11EdgeS005G029082P08AtanReduced_exact q11EdgeS005G029082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P08AtanMagnitude = N3.frac (2374920362490503489) (1086050648250000000) := by simp only [q11EdgeS005G029082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1086050648250000000 < (2374920362490503489 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G029082P08AtanShifted.lo = N3.frac (85778009389993143865078990427767438908761070130651974818726024778509152424532681292640146161207948830163690671022692304611809656133996951241571154135158230848680717167371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_730e5d30e5e78274
  have hBridge24 : q11EdgeS005G029082P08AtanShifted.hi = N3.frac (17155601878035007051870762585933631458662848792221048088863273312150243254660490715061061704956766849504579374809087673786605750288176626580633903478137789896193441481777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4cb271d35c275d8c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (17155601878035007051870762585933631458662848792221048088863273312150243254660490715061061704956766849504579374809087673786605750288176626580633903478137789896193441481777 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P08AtanShifted.hi) = N3.frac (45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (85778009389993143865078990427767438908761070130651974818726024778509152424532681292640146161207948830163690671022692304611809656133996951241571154135158230848680717167371 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P08AtanShifted.lo) = N3.frac (228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G029082P08AtanPositive.lo = N3.frac (45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a92692b720f7f30
  have hBridge46 : q11EdgeS005G029082P08AtanPositive.hi = N3.frac (228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5399c1c31fcce36
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G029082P08AtanShifted.hi) = q11EdgeS005G029082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G029082P08AtanShifted.lo) = q11EdgeS005G029082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G029082P08AtanValue_exact : atanI q11EdgeS005G029082P08AtanArgument = q11EdgeS005G029082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082P08AtanArgument q11EdgeS005G029082P08AtanMagnitude q11EdgeS005G029082P08AtanPositive q11EdgeS005G029082P08AtanValue
    q11EdgeS005G029082P08AtanMagnitude_exact q11EdgeS005G029082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P08AtanArgument = N3.frac (-2374920362490503489) (1086050648250000000) := by simp only [q11EdgeS005G029082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2374920362490503489 : Int) * 1 < (0 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P08AtanPositive.lo = N3.frac (45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a92692b720f7f30
  have hBridge10 : q11EdgeS005G029082P08AtanPositive.hi = N3.frac (228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5399c1c31fcce36
  have hBridge11 : (-q11EdgeS005G029082P08AtanPositive.hi) = N3.frac (-228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1255519659513 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184101346490102723846579560379258664617096672121486744323563191034910547383234817941230891554868603163359289195991397032366137494174515849096791395672798158026800004857856 rfl
  have hInt14 : (-228368216988865592707819956618561490564394377987820330951043691572871897934975769803911382716957899072248354639473500061784404276198292912940406759807572453674546706535669 : Int) * 1099511627776 < ((-1255519659513 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15890352637341002464651084550210741594381519290201967485077840426529267692514646746156398631790946477023863319370396856807841619743408860765382439591201841973199995142143 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082P08AtanPositive.hi)) = N3.frac (-1255519659513) 1099511627776 := root129_rdn_cert (-1255519659513 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082P08AtanPositive.lo) = N3.frac (-45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1255519659511 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (-45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36820270291936257388039818469023956627049909255082888824606101432132763501732361489893100403448029031218110988222916878652048092837461102059032462317405160670557013803007 rfl
  have hInt19 : (-45673643397736740262509035124204710709657010186543943658879191766714278105432558472787804255600653266290442397103491249852253883662919552366587700196490422298589869423567 : Int) * 1099511627776 ≤ (-1255519659511 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3178069533552487874206310516869924615245729027254853537122104860155199513417531447584357633883880896858519514849441899182747729946123839913402304735394839329442986196992 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082P08AtanPositive.lo)) = N3.frac (-1255519659511) 1099511627776 := root129_rup_cert (-1255519659511 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P08AtanValue.lo = N3.frac (-1255519659513) (1099511627776) := by simp only [q11EdgeS005G029082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082P08AtanValue.hi = N3.frac (-1255519659511) (1099511627776) := by simp only [q11EdgeS005G029082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1255519659513 : Int) * 1099511627776 = (-1255519659513 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082P08AtanPositive.hi)) = q11EdgeS005G029082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1255519659511 : Int) * 1099511627776 = (-1255519659511 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082P08AtanPositive.lo)) = q11EdgeS005G029082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082P08 : EV := ⟨⟨((234071060319 : Rat) / 1099511627776), ((117035530161 : Rat) / 549755813888)⟩, ⟨((671396443801 : Rat) / 2199023255552), ((671396443803 : Rat) / 2199023255552)⟩, ⟨((-1255519659513 : Rat) / 1099511627776), ((-1255519659511 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G029082P08AtU_exact : edge q11EdgeS005G029082P08U q11EdgeS005G029082Y = q11EdgeS005G029082P08 := by
  refine q11Edge082_exact q11EdgeS005G029082P08U q11EdgeS005G029082Y q11EdgeS005G029082P08LogArgument q11EdgeS005G029082P08AtanArgument q11EdgeS005G029082P08LogValue q11EdgeS005G029082P08AtanValue q11EdgeS005G029082P08
    q11EdgeS005G029082P08LogArgument_exact q11EdgeS005G029082P08AtanArgument_exact q11EdgeS005G029082P08LogValue_exact q11EdgeS005G029082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P08U = N3.frac (-2374920362490503489) (1924364635402445000) := by simp only [q11EdgeS005G029082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-2374920362490503489 : Int) * 1 < (0 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082P08LogValue.lo = N3.frac (671396443801) (1099511627776) := by simp only [q11EdgeS005G029082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082P08LogValue.hi = N3.frac (671396443803) (1099511627776) := by simp only [q11EdgeS005G029082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (671396443801 : Int) * (2199023255552 : Int) = (671396443801 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.lo) = N3.frac (671396443801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (671396443803 : Int) * (2199023255552 : Int) = (671396443803 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.hi) = N3.frac (671396443803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082P08AtanValue.lo = N3.frac (-1255519659513) (1099511627776) := by simp only [q11EdgeS005G029082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082P08AtanValue.hi = N3.frac (-1255519659511) (1099511627776) := by simp only [q11EdgeS005G029082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((671396443803 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1527626811749 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1527626811749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2374920362490503489 : Int) * (-1527626811749 : Int) * (4231722585411822117600624640000 : Int) = (3627992021509147214190830692261 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.hi) - (1 : Rat))) = N3.frac (3627992021509147214190830692261) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-1255519659513 : Int) * (26448266158823888235003904 : Int) = (-17044474251308911616278125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082P08AtanValue.lo) = N3.frac (-17044474251308911616278125) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3627992021509147214190830692261 : Int) * 26448266158823888235003904 + (-17044474251308911616278125 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (900876141299721355586330692261 : Int) * 4231722585411822117600624640000 * 26448266158823888235003904 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P08AtanValue.lo)) = N3.frac (900876141299721355586330692261) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((671396443801 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1527626811751 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1527626811751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2374920362490503489 : Int) * (-1527626811751 : Int) * (4231722585411822117600624640000 : Int) = (3627992021513897054915811699239 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.lo) - (1 : Rat))) = N3.frac (3627992021513897054915811699239) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-1255519659511 : Int) * (26448266158823888235003904 : Int) = (-17044474251281760350071875 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082P08AtanValue.hi) = N3.frac (-17044474251281760350071875) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3627992021513897054915811699239 : Int) * 26448266158823888235003904 + (-17044474251281760350071875 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (900876141308815398904311699239 : Int) * 4231722585411822117600624640000 * 26448266158823888235003904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P08AtanValue.hi)) = N3.frac (900876141308815398904311699239) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt79 : (234071060319 : Int) * 4231722585411822117600624640000 ≤ (900876141299721355586330692261 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (900876141299721355586330692261 : Int) * 1099511627776 < ((234071060319 : Int)+1) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P08AtanValue.lo))) = N3.frac (234071060319) 1099511627776 := root129_rdn_cert (234071060319 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt83 : ((234071060322 : Int)-1) * 4231722585411822117600624640000 < (900876141308815398904311699239 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (900876141308815398904311699239 : Int) * 1099511627776 ≤ (234071060322 : Int) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P08AtanValue.hi))) = N3.frac (234071060322) 1099511627776 := root129_rup_cert (234071060322 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082P08.g.lo = N3.frac (234071060319) (1099511627776) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (234071060319 : Int) * 1099511627776 = (234071060319 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P08AtanValue.lo))) = q11EdgeS005G029082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082P08.g.hi = N3.frac (117035530161) (549755813888) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (234071060322 : Int) * 549755813888 = (117035530161 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P08AtanValue.hi))) = q11EdgeS005G029082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082P08.l.lo = N3.frac (671396443801) (2199023255552) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (671396443801 : Int) * 2199023255552 = (671396443801 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.lo) = q11EdgeS005G029082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082P08.l.hi = N3.frac (671396443803) (2199023255552) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (671396443803 : Int) * 2199023255552 = (671396443803 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P08LogValue.hi) = q11EdgeS005G029082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082P08.a.lo = N3.frac (-1255519659513) (1099511627776) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1255519659513 : Int) * 1099511627776 = (-1255519659513 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082P08AtanValue.lo = q11EdgeS005G029082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082P08.a.hi = N3.frac (-1255519659511) (1099511627776) := by simp only [q11EdgeS005G029082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1255519659511 : Int) * 1099511627776 = (-1255519659511 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082P08AtanValue.hi = q11EdgeS005G029082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082P08_exact : edge (q11EdgeS005G029082X - pinnedEdge 8) q11EdgeS005G029082Y = q11EdgeS005G029082P08 := by
  rw [q11EdgeS005G029082P08U_exact]
  exact q11EdgeS005G029082P08AtU_exact

end Li2Lean.P0.Q11Data
end
