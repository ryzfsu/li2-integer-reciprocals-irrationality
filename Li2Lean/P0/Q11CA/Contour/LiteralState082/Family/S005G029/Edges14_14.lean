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

def q11EdgeS005G029082E0U : Rat := ((30535431762552761 : Rat) / 1924364635402445000)
def q11EdgeS005G029082E0LogArgument : Rat := ((1180438423157170744078736695308723121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082E0AtanArgument : Rat := ((30535431762552761 : Rat) / 1086050648250000000)
theorem q11EdgeS005G029082E0U_exact : q11EdgeS005G029082X = q11EdgeS005G029082E0U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E0U = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30535431762552761 : Int) * 1924364635402445000 = (30535431762552761 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082X = q11EdgeS005G029082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G029082E0LogArgument_exact : q11EdgeS005G029082E0U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082E0LogArgument := by
  have hBridge1 : q11EdgeS005G029082E0U = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30535431762552761 : Int) * (30535431762552761 : Int) * (3703179249987585076227111978025000000 : Int) = (932412592925516016236695308723121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0U * q11EdgeS005G029082E0U) = N3.frac (932412592925516016236695308723121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0U ^ 2) = (q11EdgeS005G029082E0U * q11EdgeS005G029082E0U) := pow_two q11EdgeS005G029082E0U
  have hBridge8 : (q11EdgeS005G029082E0U ^ 2) = N3.frac (932412592925516016236695308723121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((932412592925516016236695308723121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (1180438423157170744078736695308723121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082E0U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (1180438423157170744078736695308723121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082E0LogArgument = N3.frac (1180438423157170744078736695308723121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1180438423157170744078736695308723121 : Int) * 3703179249987585076227111978025000000 = (1180438423157170744078736695308723121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082E0U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082E0AtanArgument_exact : q11EdgeS005G029082E0U / q11EdgeS005G029082Y = q11EdgeS005G029082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G029082E0U = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (30535431762552761 : Int) * 384872927080489 * (1086050648250000000 : Int) = (30535431762552761 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0U / q11EdgeS005G029082Y) = N3.frac (30535431762552761) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082E0AtanArgument = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30535431762552761 : Int) * 1086050648250000000 = (30535431762552761 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082E0U / q11EdgeS005G029082Y) = q11EdgeS005G029082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082E0LogK : Int := -2
def q11EdgeS005G029082E0LogDown : Rat := ((1401936751659 : Rat) / 1099511627776)
def q11EdgeS005G029082E0LogUp : Rat := ((350484187915 : Rat) / 274877906944)
def q11EdgeS005G029082E0LogY : Rat := ((302425123883 : Rat) / 2501448379435)
theorem q11EdgeS005G029082E0LogK_exact : logRed q11EdgeS005G029082E0LogArgument = q11EdgeS005G029082E0LogK := by
  have hBridge1 : q11EdgeS005G029082E0LogArgument = N3.frac (1180438423157170744078736695308723121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1701523250108907517099965263232356719 : Int) * 1180438423157170744078736695308723121 + (542383526892617118970748694903567899 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082E0LogArgument.num = (1180438423157170744078736695308723121 : Int) ∧ q11EdgeS005G029082E0LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (-1701523250108907517099965263232356719) (542383526892617118970748694903567899) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 119 ≤ 1180438423157170744078736695308723121 := by decide +kernel
  have hInt6 : (1180438423157170744078736695308723121 : Nat) < 2 ^ (119 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1180438423157170744078736695308723121 = 119 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1180438423157170744078736695308723121 : Int) * 4 * (925794812496896269056777994506250000 : Int) = (1180438423157170744078736695308723121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082E0LogArgument / pow2z (-2 : Int)) = N3.frac (1180438423157170744078736695308723121) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (925794812496896269056777994506250000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (1180438423157170744078736695308723121 : Int) * 3 ≤ (4 : Int) * 925794812496896269056777994506250000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082E0LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (925794812496896269056777994506250000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 925794812496896269056777994506250000 ≤ (1180438423157170744078736695308723121 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082E0LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (119 : Int) - 121 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082E0LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1180438423157170744078736695308723121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G029082E0LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G029082E0LogDown_exact : rdn (q11EdgeS005G029082E0LogArgument / pow2z q11EdgeS005G029082E0LogK) = q11EdgeS005G029082E0LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G029082E0LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G029082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G029082E0LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G029082E0LogArgument = N3.frac (1180438423157170744078736695308723121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1180438423157170744078736695308723121 : Int) * 4 * (925794812496896269056777994506250000 : Int) = (1180438423157170744078736695308723121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082E0LogArgument / pow2z q11EdgeS005G029082E0LogK) = N3.frac (1180438423157170744078736695308723121) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (925794812496896269056777994506250000 : Nat) := by decide +kernel
  have hInt18 : (1401936751659 : Int) * 925794812496896269056777994506250000 ≤ (1180438423157170744078736695308723121 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (1180438423157170744078736695308723121 : Int) * 1099511627776 < ((1401936751659 : Int)+1) * 925794812496896269056777994506250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G029082E0LogArgument / pow2z q11EdgeS005G029082E0LogK)) = N3.frac (1401936751659) 1099511627776 := root129_rdn_cert (1401936751659 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082E0LogDown = N3.frac (1401936751659) (1099511627776) := by simp only [q11EdgeS005G029082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1401936751659 : Int) * 1099511627776 = (1401936751659 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G029082E0LogArgument / pow2z q11EdgeS005G029082E0LogK)) = q11EdgeS005G029082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G029082E0LogUp_exact : rup (q11EdgeS005G029082E0LogArgument / pow2z q11EdgeS005G029082E0LogK) = q11EdgeS005G029082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G029082E0LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G029082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G029082E0LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G029082E0LogArgument = N3.frac (1180438423157170744078736695308723121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (925794812496896269056777994506250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1180438423157170744078736695308723121 : Int) * 4 * (925794812496896269056777994506250000 : Int) = (1180438423157170744078736695308723121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082E0LogArgument / pow2z q11EdgeS005G029082E0LogK) = N3.frac (1180438423157170744078736695308723121) (925794812496896269056777994506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (925794812496896269056777994506250000 : Nat) := by decide +kernel
  have hInt25 : ((1401936751660 : Int)-1) * 925794812496896269056777994506250000 < (1180438423157170744078736695308723121 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (1180438423157170744078736695308723121 : Int) * 1099511627776 ≤ (1401936751660 : Int) * 925794812496896269056777994506250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G029082E0LogArgument / pow2z q11EdgeS005G029082E0LogK)) = N3.frac (1401936751660) 1099511627776 := root129_rup_cert (1401936751660 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G029082E0LogUp = N3.frac (350484187915) (274877906944) := by simp only [q11EdgeS005G029082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1401936751660 : Int) * 274877906944 = (350484187915 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G029082E0LogArgument / pow2z q11EdgeS005G029082E0LogK)) = q11EdgeS005G029082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G029082E0LogY_exact : logCoordinate q11EdgeS005G029082E0LogDown = q11EdgeS005G029082E0LogY := by
  have hBridge1 : q11EdgeS005G029082E0LogDown = N3.frac (1401936751659) (1099511627776) := by simp only [q11EdgeS005G029082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1401936751659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (302425123883 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082E0LogDown - (1 : Rat)) = N3.frac (302425123883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1401936751659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2501448379435 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082E0LogDown + (1 : Rat)) = N3.frac (2501448379435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (302425123883 : Int) * 1099511627776 * (2501448379435 : Int) = (302425123883 : Int) * 1099511627776 * (2501448379435 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082E0LogDown - (1 : Rat)) / (q11EdgeS005G029082E0LogDown + (1 : Rat))) = N3.frac (302425123883) (2501448379435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082E0LogDown = ((q11EdgeS005G029082E0LogDown - (1 : Rat)) / (q11EdgeS005G029082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082E0LogDown = N3.frac (302425123883) (2501448379435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (302425123883 : Int) * 2501448379435 = (302425123883 : Int) * 2501448379435 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082E0LogDown = q11EdgeS005G029082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082E0LogH0 : Rat := ((6680026874673595668417631035486789526243771778125860987067649015191917197826043075227108226801631126340055798285824498994787612 : Rat) / 6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125)
def q11EdgeS005G029082E0LogH1 : Rat := ((357253430920222937646283635152342524092618052873443290690973610189042359935378671420602991760186471783 : Rat) / 1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125)
def q11EdgeS005G029082E0LogH2 : Rat := ((34314280982264328126412253098164867739111863624184244347848443874142940994272 : Rat) / 169778426864889635268592008175809811499784179894806566220697775480309594328125)
def q11EdgeS005G029082E0LogH3 : Rat := ((3920750741208028810649089218598904466464221121596223 : Rat) / 27133099971992844809333838881580299269042987898233125)
def q11EdgeS005G029082E0LogH4 : Rat := ((69652832544758696113090676 : Rat) / 619467155502820785361003275)
def q11EdgeS005G029082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082E0LogP1 : Rat := ((91460955555647896997689 : Rat) / 6257243994977987730919225)
def q11EdgeS005G029082E0LogP2 : Rat := ((8365106391152199915045122903944404420071340721 : Rat) / 39153102412688087747956477462597834443063474600625)
def q11EdgeS005G029082E0LogP3 : Rat := ((765080623859437528986593337735576962845518032372178097979328868593769 : Rat) / 244990514956550700243278511076204634198822770410976286032752922771009515625)
def q11EdgeS005G029082E0LogP4 : Rat := ((69975004935295381845130394128471375675346660993732636473315677859517551510481863138472799841 : Rat) / 1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625)
def q11EdgeS005G029082E0LogP5 : Rat := ((6399980816393293165345075706169600270253146948420465524471027416610667997290920112679095162975215592640573736567449 : Rat) / 9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625)
def q11EdgeS005G029082E0LogP6 : Rat := ((585348361005146129951919645195350727619426757197706331709940155189923283862172962434451856204996806223447263945085057816337669599545625361 : Rat) / 60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625)
theorem q11EdgeS005G029082E0LogH6_exact : hsum (q11EdgeS005G029082E0LogY ^ 2) 6 0 = q11EdgeS005G029082E0LogH6 := by
  have hBridge1 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge8 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082E0LogH5_exact : hsum (q11EdgeS005G029082E0LogY ^ 2) 5 1 = q11EdgeS005G029082E0LogH5 := by
  have hBridge1 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge8 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91460955555647896997689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6257243994977987730919225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH6)) = q11EdgeS005G029082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 5 0 q11EdgeS005G029082E0LogH6 q11EdgeS005G029082E0LogH5 q11EdgeS005G029082E0LogH6_exact hBridge32
theorem q11EdgeS005G029082E0LogH4_exact : hsum (q11EdgeS005G029082E0LogY ^ 2) 4 2 = q11EdgeS005G029082E0LogH4 := by
  have hBridge1 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge8 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E0LogH4 = N3.frac (69652832544758696113090676) (619467155502820785361003275) := by simp only [q11EdgeS005G029082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68829683944757865040111475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91460955555647896997689 : Int) * (1 : Int) * (68829683944757865040111475 : Int) = (91460955555647896997689 : Int) * 6257243994977987730919225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH5) = N3.frac (91460955555647896997689) (68829683944757865040111475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68829683944757865040111475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (619467155502820785361003275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68829683944757865040111475 + (91460955555647896997689 : Int) * 9) * (619467155502820785361003275 : Int) = (69652832544758696113090676 : Int) * 9 * 68829683944757865040111475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH5)) = N3.frac (69652832544758696113090676) (619467155502820785361003275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (619467155502820785361003275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (619467155502820785361003275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69652832544758696113090676 : Int) * 619467155502820785361003275 = (69652832544758696113090676 : Int) * 619467155502820785361003275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH5)) = q11EdgeS005G029082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 4 1 q11EdgeS005G029082E0LogH5 q11EdgeS005G029082E0LogH4 q11EdgeS005G029082E0LogH5_exact hBridge32
theorem q11EdgeS005G029082E0LogH3_exact : hsum (q11EdgeS005G029082E0LogY ^ 2) 3 3 = q11EdgeS005G029082E0LogH3 := by
  have hBridge1 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge8 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E0LogH3 = N3.frac (3920750741208028810649089218598904466464221121596223) (27133099971992844809333838881580299269042987898233125) := by simp only [q11EdgeS005G029082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E0LogH4 = N3.frac (69652832544758696113090676) (619467155502820785361003275) := by simp only [q11EdgeS005G029082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (619467155502820785361003275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3876157138856120687047691268797185609863283985461875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91460955555647896997689 : Int) * (69652832544758696113090676 : Int) * (3876157138856120687047691268797185609863283985461875 : Int) = (6370514621701160514485421400245550942991019447764 : Int) * 6257243994977987730919225 * 619467155502820785361003275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH4) = N3.frac (6370514621701160514485421400245550942991019447764) (3876157138856120687047691268797185609863283985461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3876157138856120687047691268797185609863283985461875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27133099971992844809333838881580299269042987898233125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3876157138856120687047691268797185609863283985461875 + (6370514621701160514485421400245550942991019447764 : Int) * 7) * (27133099971992844809333838881580299269042987898233125 : Int) = (3920750741208028810649089218598904466464221121596223 : Int) * 7 * 3876157138856120687047691268797185609863283985461875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH4)) = N3.frac (3920750741208028810649089218598904466464221121596223) (27133099971992844809333838881580299269042987898233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27133099971992844809333838881580299269042987898233125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27133099971992844809333838881580299269042987898233125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3920750741208028810649089218598904466464221121596223 : Int) * 27133099971992844809333838881580299269042987898233125 = (3920750741208028810649089218598904466464221121596223 : Int) * 27133099971992844809333838881580299269042987898233125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH4)) = q11EdgeS005G029082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 3 2 q11EdgeS005G029082E0LogH4 q11EdgeS005G029082E0LogH3 q11EdgeS005G029082E0LogH4_exact hBridge32
theorem q11EdgeS005G029082E0LogH2_exact : hsum (q11EdgeS005G029082E0LogY ^ 2) 2 4 = q11EdgeS005G029082E0LogH2 := by
  have hBridge1 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge8 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E0LogH2 = N3.frac (34314280982264328126412253098164867739111863624184244347848443874142940994272) (169778426864889635268592008175809811499784179894806566220697775480309594328125) := by simp only [q11EdgeS005G029082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E0LogH3 = N3.frac (3920750741208028810649089218598904466464221121596223) (27133099971992844809333838881580299269042987898233125) := by simp only [q11EdgeS005G029082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27133099971992844809333838881580299269042987898233125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (169778426864889635268592008175809811499784179894806566220697775480309594328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91460955555647896997689 : Int) * (3920750741208028810649089218598904466464221121596223 : Int) * (169778426864889635268592008175809811499784179894806566220697775480309594328125 : Int) = (358595609286401072693851463002905439155027645222931103708888778081022128647 : Int) * 6257243994977987730919225 * 27133099971992844809333838881580299269042987898233125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH3) = N3.frac (358595609286401072693851463002905439155027645222931103708888778081022128647) (169778426864889635268592008175809811499784179894806566220697775480309594328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (169778426864889635268592008175809811499784179894806566220697775480309594328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (169778426864889635268592008175809811499784179894806566220697775480309594328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 169778426864889635268592008175809811499784179894806566220697775480309594328125 + (358595609286401072693851463002905439155027645222931103708888778081022128647 : Int) * 5) * (169778426864889635268592008175809811499784179894806566220697775480309594328125 : Int) = (34314280982264328126412253098164867739111863624184244347848443874142940994272 : Int) * 5 * 169778426864889635268592008175809811499784179894806566220697775480309594328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH3)) = N3.frac (34314280982264328126412253098164867739111863624184244347848443874142940994272) (169778426864889635268592008175809811499784179894806566220697775480309594328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169778426864889635268592008175809811499784179894806566220697775480309594328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (169778426864889635268592008175809811499784179894806566220697775480309594328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34314280982264328126412253098164867739111863624184244347848443874142940994272 : Int) * 169778426864889635268592008175809811499784179894806566220697775480309594328125 = (34314280982264328126412253098164867739111863624184244347848443874142940994272 : Int) * 169778426864889635268592008175809811499784179894806566220697775480309594328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH3)) = q11EdgeS005G029082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 2 3 q11EdgeS005G029082E0LogH3 q11EdgeS005G029082E0LogH2 q11EdgeS005G029082E0LogH3_exact hBridge32
theorem q11EdgeS005G029082E0LogH1_exact : hsum (q11EdgeS005G029082E0LogY ^ 2) 1 5 = q11EdgeS005G029082E0LogH1 := by
  have hBridge1 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge8 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E0LogH1 = N3.frac (357253430920222937646283635152342524092618052873443290690973610189042359935378671420602991760186471783) (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125) := by simp only [q11EdgeS005G029082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E0LogH2 = N3.frac (34314280982264328126412253098164867739111863624184244347848443874142940994272) (169778426864889635268592008175809811499784179894806566220697775480309594328125) := by simp only [q11EdgeS005G029082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (169778426864889635268592008175809811499784179894806566220697775480309594328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91460955555647896997689 : Int) * (34314280982264328126412253098164867739111863624184244347848443874142940994272 : Int) * (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 : Int) = (3138416927842891577657993310268773277594766500508444745191257067573647714546946736829181509346237408 : Int) * 6257243994977987730919225 * 169778426864889635268592008175809811499784179894806566220697775480309594328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH2) = N3.frac (3138416927842891577657993310268773277594766500508444745191257067573647714546946736829181509346237408) (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 + (3138416927842891577657993310268773277594766500508444745191257067573647714546946736829181509346237408 : Int) * 3) * (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 : Int) = (357253430920222937646283635152342524092618052873443290690973610189042359935378671420602991760186471783 : Int) * 3 * 1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH2)) = N3.frac (357253430920222937646283635152342524092618052873443290690973610189042359935378671420602991760186471783) (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (357253430920222937646283635152342524092618052873443290690973610189042359935378671420602991760186471783 : Int) * 1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 = (357253430920222937646283635152342524092618052873443290690973610189042359935378671420602991760186471783 : Int) * 1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH2)) = q11EdgeS005G029082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 1 4 q11EdgeS005G029082E0LogH2 q11EdgeS005G029082E0LogH1 q11EdgeS005G029082E0LogH2_exact hBridge32
theorem q11EdgeS005G029082E0LogH0_exact : hsum (q11EdgeS005G029082E0LogY ^ 2) 0 6 = q11EdgeS005G029082E0LogH0 := by
  have hBridge1 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge8 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082E0LogH0 = N3.frac (6680026874673595668417631035486789526243771778125860987067649015191917197826043075227108226801631126340055798285824498994787612) (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125) := by simp only [q11EdgeS005G029082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082E0LogH1 = N3.frac (357253430920222937646283635152342524092618052873443290690973610189042359935378671420602991760186471783) (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125) := by simp only [q11EdgeS005G029082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (91460955555647896997689 : Int) * (357253430920222937646283635152342524092618052873443290690973610189042359935378671420602991760186471783 : Int) * (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 : Int) = (32674740167497236276065590867367814269635192220943608235124587568696180714395791303622894081945180421156660625115999414709487 : Int) * 6257243994977987730919225 * 1062345041977140138205876925526221252445069859118804537837347059364406136662495174051321430752520703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH1) = N3.frac (32674740167497236276065590867367814269635192220943608235124587568696180714395791303622894081945180421156660625115999414709487) (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 + (32674740167497236276065590867367814269635192220943608235124587568696180714395791303622894081945180421156660625115999414709487 : Int) * 1) * (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 : Int) = (6680026874673595668417631035486789526243771778125860987067649015191917197826043075227108226801631126340055798285824498994787612 : Int) * 1 * 6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH1)) = N3.frac (6680026874673595668417631035486789526243771778125860987067649015191917197826043075227108226801631126340055798285824498994787612) (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6680026874673595668417631035486789526243771778125860987067649015191917197826043075227108226801631126340055798285824498994787612 : Int) * 6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 = (6680026874673595668417631035486789526243771778125860987067649015191917197826043075227108226801631126340055798285824498994787612 : Int) * 6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082E0LogY ^ 2) * q11EdgeS005G029082E0LogH1)) = q11EdgeS005G029082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 0 5 q11EdgeS005G029082E0LogH1 q11EdgeS005G029082E0LogH0 q11EdgeS005G029082E0LogH1_exact hBridge32
theorem q11EdgeS005G029082E0LogP0_exact : (q11EdgeS005G029082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082E0LogP0 := by
  have hBridge1 : q11EdgeS005G029082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082E0LogP1_exact : (q11EdgeS005G029082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082E0LogP1 := by
  have hBridge1 : q11EdgeS005G029082E0LogP1 = N3.frac (91460955555647896997689) (6257243994977987730919225) := by simp only [q11EdgeS005G029082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge10 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (91460955555647896997689 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 1 * 6257243994977987730919225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E0LogP0 * (q11EdgeS005G029082E0LogY ^ 2)) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (91460955555647896997689 : Int) * 6257243994977987730919225 = (91460955555647896997689 : Int) * 6257243994977987730919225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E0LogP0 * (q11EdgeS005G029082E0LogY ^ 2)) = q11EdgeS005G029082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 0 q11EdgeS005G029082E0LogP0 q11EdgeS005G029082E0LogP1 q11EdgeS005G029082E0LogP0_exact hBridge19
theorem q11EdgeS005G029082E0LogP2_exact : (q11EdgeS005G029082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082E0LogP2 := by
  have hBridge1 : q11EdgeS005G029082E0LogP2 = N3.frac (8365106391152199915045122903944404420071340721) (39153102412688087747956477462597834443063474600625) := by simp only [q11EdgeS005G029082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E0LogP1 = N3.frac (91460955555647896997689) (6257243994977987730919225) := by simp only [q11EdgeS005G029082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge10 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge9.trans hBridge8
  have hInt11 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39153102412688087747956477462597834443063474600625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (91460955555647896997689 : Int) * (91460955555647896997689 : Int) * (39153102412688087747956477462597834443063474600625 : Int) = (8365106391152199915045122903944404420071340721 : Int) * 6257243994977987730919225 * 6257243994977987730919225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E0LogP1 * (q11EdgeS005G029082E0LogY ^ 2)) = N3.frac (8365106391152199915045122903944404420071340721) (39153102412688087747956477462597834443063474600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39153102412688087747956477462597834443063474600625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39153102412688087747956477462597834443063474600625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8365106391152199915045122903944404420071340721 : Int) * 39153102412688087747956477462597834443063474600625 = (8365106391152199915045122903944404420071340721 : Int) * 39153102412688087747956477462597834443063474600625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E0LogP1 * (q11EdgeS005G029082E0LogY ^ 2)) = q11EdgeS005G029082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 1 q11EdgeS005G029082E0LogP1 q11EdgeS005G029082E0LogP2 q11EdgeS005G029082E0LogP1_exact hBridge19
theorem q11EdgeS005G029082E0LogP3_exact : (q11EdgeS005G029082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082E0LogP3 := by
  have hBridge1 : q11EdgeS005G029082E0LogP3 = N3.frac (765080623859437528986593337735576962845518032372178097979328868593769) (244990514956550700243278511076204634198822770410976286032752922771009515625) := by simp only [q11EdgeS005G029082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E0LogP2 = N3.frac (8365106391152199915045122903944404420071340721) (39153102412688087747956477462597834443063474600625) := by simp only [q11EdgeS005G029082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge10 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge9.trans hBridge8
  have hInt11 : (39153102412688087747956477462597834443063474600625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (244990514956550700243278511076204634198822770410976286032752922771009515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8365106391152199915045122903944404420071340721 : Int) * (91460955555647896997689 : Int) * (244990514956550700243278511076204634198822770410976286032752922771009515625 : Int) = (765080623859437528986593337735576962845518032372178097979328868593769 : Int) * 39153102412688087747956477462597834443063474600625 * 6257243994977987730919225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E0LogP2 * (q11EdgeS005G029082E0LogY ^ 2)) = N3.frac (765080623859437528986593337735576962845518032372178097979328868593769) (244990514956550700243278511076204634198822770410976286032752922771009515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244990514956550700243278511076204634198822770410976286032752922771009515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (244990514956550700243278511076204634198822770410976286032752922771009515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (765080623859437528986593337735576962845518032372178097979328868593769 : Int) * 244990514956550700243278511076204634198822770410976286032752922771009515625 = (765080623859437528986593337735576962845518032372178097979328868593769 : Int) * 244990514956550700243278511076204634198822770410976286032752922771009515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E0LogP2 * (q11EdgeS005G029082E0LogY ^ 2)) = q11EdgeS005G029082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 2 q11EdgeS005G029082E0LogP2 q11EdgeS005G029082E0LogP3 q11EdgeS005G029082E0LogP2_exact hBridge19
theorem q11EdgeS005G029082E0LogP4_exact : (q11EdgeS005G029082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082E0LogP4 := by
  have hBridge1 : q11EdgeS005G029082E0LogP4 = N3.frac (69975004935295381845130394128471375675346660993732636473315677859517551510481863138472799841) (1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625) := by simp only [q11EdgeS005G029082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E0LogP3 = N3.frac (765080623859437528986593337735576962845518032372178097979328868593769) (244990514956550700243278511076204634198822770410976286032752922771009515625) := by simp only [q11EdgeS005G029082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge10 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge9.trans hBridge8
  have hInt11 : (244990514956550700243278511076204634198822770410976286032752922771009515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (765080623859437528986593337735576962845518032372178097979328868593769 : Int) * (91460955555647896997689 : Int) * (1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625 : Int) = (69975004935295381845130394128471375675346660993732636473315677859517551510481863138472799841 : Int) * 244990514956550700243278511076204634198822770410976286032752922771009515625 * 6257243994977987730919225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E0LogP3 * (q11EdgeS005G029082E0LogY ^ 2)) = N3.frac (69975004935295381845130394128471375675346660993732636473315677859517551510481863138472799841) (1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69975004935295381845130394128471375675346660993732636473315677859517551510481863138472799841 : Int) * 1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625 = (69975004935295381845130394128471375675346660993732636473315677859517551510481863138472799841 : Int) * 1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E0LogP3 * (q11EdgeS005G029082E0LogY ^ 2)) = q11EdgeS005G029082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 3 q11EdgeS005G029082E0LogP3 q11EdgeS005G029082E0LogP4 q11EdgeS005G029082E0LogP3_exact hBridge19
theorem q11EdgeS005G029082E0LogP5_exact : (q11EdgeS005G029082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082E0LogP5 := by
  have hBridge1 : q11EdgeS005G029082E0LogP5 = N3.frac (6399980816393293165345075706169600270253146948420465524471027416610667997290920112679095162975215592640573736567449) (9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625) := by simp only [q11EdgeS005G029082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E0LogP4 = N3.frac (69975004935295381845130394128471375675346660993732636473315677859517551510481863138472799841) (1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625) := by simp only [q11EdgeS005G029082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge10 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge9.trans hBridge8
  have hInt11 : (1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69975004935295381845130394128471375675346660993732636473315677859517551510481863138472799841 : Int) * (91460955555647896997689 : Int) * (9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625 : Int) = (6399980816393293165345075706169600270253146948420465524471027416610667997290920112679095162975215592640573736567449 : Int) * 1532965428538441757872838276372613639891875698584133532232824039486877542081522617678674503250390625 * 6257243994977987730919225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E0LogP4 * (q11EdgeS005G029082E0LogY ^ 2)) = N3.frac (6399980816393293165345075706169600270253146948420465524471027416610667997290920112679095162975215592640573736567449) (9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6399980816393293165345075706169600270253146948420465524471027416610667997290920112679095162975215592640573736567449 : Int) * 9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625 = (6399980816393293165345075706169600270253146948420465524471027416610667997290920112679095162975215592640573736567449 : Int) * 9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E0LogP4 * (q11EdgeS005G029082E0LogY ^ 2)) = q11EdgeS005G029082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 4 q11EdgeS005G029082E0LogP4 q11EdgeS005G029082E0LogP5 q11EdgeS005G029082E0LogP4_exact hBridge19
theorem q11EdgeS005G029082E0LogP6_exact : (q11EdgeS005G029082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082E0LogP6 := by
  have hBridge1 : q11EdgeS005G029082E0LogP6 = N3.frac (585348361005146129951919645195350727619426757197706331709940155189923283862172962434451856204996806223447263945085057816337669599545625361) (60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625) := by simp only [q11EdgeS005G029082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E0LogP5 = N3.frac (6399980816393293165345075706169600270253146948420465524471027416610667997290920112679095162975215592640573736567449) (9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625) := by simp only [q11EdgeS005G029082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge10 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge9.trans hBridge8
  have hInt11 : (9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6399980816393293165345075706169600270253146948420465524471027416610667997290920112679095162975215592640573736567449 : Int) * (91460955555647896997689 : Int) * (60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625 : Int) = (585348361005146129951919645195350727619426757197706331709940155189923283862172962434451856204996806223447263945085057816337669599545625361 : Int) * 9592138722231022268602547539133364663743342836803632581287914036974344902037009067710657045771552591513562969207371572265625 * 6257243994977987730919225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E0LogP5 * (q11EdgeS005G029082E0LogY ^ 2)) = N3.frac (585348361005146129951919645195350727619426757197706331709940155189923283862172962434451856204996806223447263945085057816337669599545625361) (60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (585348361005146129951919645195350727619426757197706331709940155189923283862172962434451856204996806223447263945085057816337669599545625361 : Int) * 60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625 = (585348361005146129951919645195350727619426757197706331709940155189923283862172962434451856204996806223447263945085057816337669599545625361 : Int) * 60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E0LogP5 * (q11EdgeS005G029082E0LogY ^ 2)) = q11EdgeS005G029082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0LogY ^ 2) 5 q11EdgeS005G029082E0LogP5 q11EdgeS005G029082E0LogP6 q11EdgeS005G029082E0LogP5_exact hBridge19
def q11EdgeS005G029082E0LogPositive : QI := ⟨((-628539006719 : Rat) / 549755813888), ((-1257078013431 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082E0LogPositive_exact : logPos q11EdgeS005G029082E0LogArgument q11EdgeS005G029082E0LogK = q11EdgeS005G029082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082E0LogArgument q11EdgeS005G029082E0LogK q11EdgeS005G029082E0LogDown q11EdgeS005G029082E0LogUp q11EdgeS005G029082E0LogY q11EdgeS005G029082E0LogH0 q11EdgeS005G029082E0LogP6 q11EdgeS005G029082E0LogPositive
    q11EdgeS005G029082E0LogDown_exact q11EdgeS005G029082E0LogUp_exact q11EdgeS005G029082E0LogY_exact q11EdgeS005G029082E0LogH0_exact q11EdgeS005G029082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E0LogDown = N3.frac (1401936751659) (1099511627776) := by simp only [q11EdgeS005G029082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082E0LogUp = N3.frac (350484187915) (274877906944) := by simp only [q11EdgeS005G029082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082E0LogY = N3.frac (302425123883) (2501448379435) := by simp only [q11EdgeS005G029082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082E0LogH0 = N3.frac (6680026874673595668417631035486789526243771778125860987067649015191917197826043075227108226801631126340055798285824498994787612) (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125) := by simp only [q11EdgeS005G029082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082E0LogP6 = N3.frac (585348361005146129951919645195350727619426757197706331709940155189923283862172962434451856204996806223447263945085057816337669599545625361) (60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625) := by simp only [q11EdgeS005G029082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1401936751659 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2501448379435 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2501448379435 ≤ (302425123883 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G029082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (302425123883 : Int) * (6680026874673595668417631035486789526243771778125860987067649015191917197826043075227108226801631126340055798285824498994787612 : Int) * (16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 : Int) = (2020207955114931485210254256488477891684219559656892698579970414320978507572819295309252493850331754249860199181722933151295052530373737396 : Int) * 2501448379435 * 6647352134506098432141565444619421711974136585904917378832524427623221017111647283923485332719685945918899137660708499580078125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0) = N3.frac (2020207955114931485210254256488477891684219559656892698579970414320978507572819295309252493850331754249860199181722933151295052530373737396) (16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2020207955114931485210254256488477891684219559656892698579970414320978507572819295309252493850331754249860199181722933151295052530373737396 : Int) * (16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 : Int) = (4040415910229862970420508512976955783368439119313785397159940828641957015145638590618504987700663508499720398363445866302590105060747474792 : Int) * 1 * 16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) = N3.frac (4040415910229862970420508512976955783368439119313785397159940828641957015145638590618504987700663508499720398363445866302590105060747474792) (16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (150137813290814393558193000055592499286228923796577237044443072707422481769527095226531622767885722924546189628363525907298199751760275962619315701355526123046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (302425123883 : Int) * (585348361005146129951919645195350727619426757197706331709940155189923283862172962434451856204996806223447263945085057816337669599545625361 : Int) * (150137813290814393558193000055592499286228923796577237044443072707422481769527095226531622767885722924546189628363525907298199751760275962619315701355526123046875 : Int) = (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763 : Int) * 2501448379435 * 60020352418675892354310697083334593192090163759488884423253336295734640255345651774274037196142561990572332799062954854486651147502485684297119140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) = N3.frac (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763) (150137813290814393558193000055592499286228923796577237044443072707422481769527095226531622767885722924546189628363525907298199751760275962619315701355526123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2501448379435 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (302425123883 : Int) * (302425123883 : Int) * (6257243994977987730919225 : Int) = (91460955555647896997689 : Int) * 2501448379435 * 2501448379435 := by decide +kernel
  have hBridge36 : (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) = N3.frac (91460955555647896997689) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G029082E0LogY ^ 2) = (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogY) := pow_two q11EdgeS005G029082E0LogY
  have hBridge38 : (q11EdgeS005G029082E0LogY ^ 2) = N3.frac (91460955555647896997689) (6257243994977987730919225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6257243994977987730919225 - (91460955555647896997689 : Int) * 1) * (6257243994977987730919225 : Int) = (6165783039422339833921536 : Int) * 1 * 6257243994977987730919225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2)) = N3.frac (6165783039422339833921536) (6257243994977987730919225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (150137813290814393558193000055592499286228923796577237044443072707422481769527095226531622767885722924546189628363525907298199751760275962619315701355526123046875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6257243994977987730919225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (147943277185200752053277524546533104715699464703971768867228016236467380577520257249083004382339516253623763035756942889838852328420775054845182319001600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6165783039422339833921536 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763 : Int) * 6257243994977987730919225 * (147943277185200752053277524546533104715699464703971768867228016236467380577520257249083004382339516253623763035756942889838852328420775054845182319001600000000000 : Int) = (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763 : Int) * 150137813290814393558193000055592499286228923796577237044443072707422481769527095226531622767885722924546189628363525907298199751760275962619315701355526123046875 * (6165783039422339833921536 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))) = N3.frac (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763) (147943277185200752053277524546533104715699464703971768867228016236467380577520257249083004382339516253623763035756942889838852328420775054845182319001600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (147943277185200752053277524546533104715699464703971768867228016236467380577520257249083004382339516253623763035756942889838852328420775054845182319001600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (73971638592600376026638762273266552357849732351985884433614008118233690288760128624541502191169758126811881517878471444919426164210387527422591159500800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763 : Int) * (73971638592600376026638762273266552357849732351985884433614008118233690288760128624541502191169758126811881517878471444919426164210387527422591159500800000000000 : Int) = (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763 : Int) * 1 * 147943277185200752053277524546533104715699464703971768867228016236467380577520257249083004382339516253623763035756942889838852328420775054845182319001600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2)))) = N3.frac (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763) (73971638592600376026638762273266552357849732351985884433614008118233690288760128624541502191169758126811881517878471444919426164210387527422591159500800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G029082E0LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G029082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G029082E0LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G029082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((350484187915 : Int) * 1099511627776 - (1401936751659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G029082E0LogUp - q11EdgeS005G029082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1401936751659 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1401936751659 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1401936751659 : Int) = (1 : Int) * 1099511627776 * (1401936751659 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G029082E0LogUp - q11EdgeS005G029082E0LogDown) / q11EdgeS005G029082E0LogDown) = N3.frac (1) (1401936751659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (73971638592600376026638762273266552357849732351985884433614008118233690288760128624541502191169758126811881517878471444919426164210387527422591159500800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (17087448514890686862153554085124573594663288173308739304164835875311982456703589712269087006160214127293544630629926903776387443932599518834618557844684800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4040415910229862970420508512976955783368439119313785397159940828641957015145638590618504987700663508499720398363445866302590105060747474792 : Int) * 73971638592600376026638762273266552357849732351985884433614008118233690288760128624541502191169758126811881517878471444919426164210387527422591159500800000000000 - (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763 : Int) * 16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375) * (17087448514890686862153554085124573594663288173308739304164835875311982456703589712269087006160214127293544630629926903776387443932599518834618557844684800000000000 : Int) = (4152054648543684824115542759958848802512352401120527682293414447026234540274462466949073525550768152848585758588903236355483056406995871479513824762692457712134499 : Int) * 16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 * 73971638592600376026638762273266552357849732351985884433614008118233690288760128624541502191169758126811881517878471444919426164210387527422591159500800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))))) = N3.frac (4152054648543684824115542759958848802512352401120527682293414447026234540274462466949073525550768152848585758588903236355483056406995871479513824762692457712134499) (17087448514890686862153554085124573594663288173308739304164835875311982456703589712269087006160214127293544630629926903776387443932599518834618557844684800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G029082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (17087448514890686862153554085124573594663288173308739304164835875311982456703589712269087006160214127293544630629926903776387443932599518834618557844684800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((4152054648543684824115542759958848802512352401120527682293414447026234540274462466949073525550768152848585758588903236355483056406995871479513824762692457712134499 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 17087448514890686862153554085124573594663288173308739304164835875311982456703589712269087006160214127293544630629926903776387443932599518834618557844684800000000000) * (166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 : Int) = (-190782996812262926573078585870649865050988717164747802473026817522193203715099393661399836454434501731369784867565283708848822647101240445017683431158053230373900625442997 : Int) * 17087448514890686862153554085124573594663288173308739304164835875311982456703589712269087006160214127293544630629926903776387443932599518834618557844684800000000000 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))))) + ((q11EdgeS005G029082E0LogK : Rat) * L2.hi)) = N3.frac (-190782996812262926573078585870649865050988717164747802473026817522193203715099393661399836454434501731369784867565283708848822647101240445017683431158053230373900625442997) (166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (73971638592600376026638762273266552357849732351985884433614008118233690288760128624541502191169758126811881517878471444919426164210387527422591159500800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4040415910229862970420508512976955783368439119313785397159940828641957015145638590618504987700663508499720398363445866302590105060747474792 : Int) * 73971638592600376026638762273266552357849732351985884433614008118233690288760128624541502191169758126811881517878471444919426164210387527422591159500800000000000 + (177024050591692324751227315531865349535939326722961299290832142655828794515283832861812207879995461365745384177909747919078137190002108750311131596763 : Int) * 16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375) * (3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000 : Int) = (830410929725093987097780922798783164457614838521226330247884513459719798036291074003026931266585078577828732347975520769135471989121994172258959801067240101967801 : Int) * 16628008224394068067205113197947247681744557297445199240278186201748157162028762502833721714068650190540975299840598253148516803791943359375 * 73971638592600376026638762273266552357849732351985884433614008118233690288760128624541502191169758126811881517878471444919426164210387527422591159500800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))))) = N3.frac (830410929725093987097780922798783164457614838521226330247884513459719798036291074003026931266585078577828732347975520769135471989121994172258959801067240101967801) (3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1401936751659 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((830410929725093987097780922798783164457614838521226330247884513459719798036291074003026931266585078577828732347975520769135471989121994172258959801067240101967801 : Int) * 1401936751659 + (1 : Int) * 3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000) * (3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000 : Int) = (830410929727531678883044421099029995947634214414604196993690176182764452310124265872097666898321294201095374802750566143796051436941859215994608928040680101967801 : Int) * 3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000 * 1401936751659 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))))) + ((q11EdgeS005G029082E0LogUp - q11EdgeS005G029082E0LogDown) / q11EdgeS005G029082E0LogDown)) = N3.frac (830410929727531678883044421099029995947634214414604196993690176182764452310124265872097666898321294201095374802750566143796051436941859215994608928040680101967801) (3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G029082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((830410929727531678883044421099029995947634214414604196993690176182764452310124265872097666898321294201095374802750566143796051436941859215994608928040680101967801 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000) * (166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 : Int) = (-190782996811345215925287040533090465139366395103002270736070147500374793559977435319973676553514135544051139462905420206719093252189392023064441294777426845262828915328843 : Int) * 3417489702978137372430710817024914718932657634661747860832967175062396491340717942453817401232042825458708926125985380755277488786519903766923711568936960000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))))) + ((q11EdgeS005G029082E0LogUp - q11EdgeS005G029082E0LogDown) / q11EdgeS005G029082E0LogDown)) + ((q11EdgeS005G029082E0LogK : Rat) * L2.lo)) = N3.frac (-190782996811345215925287040533090465139366395103002270736070147500374793559977435319973676553514135544051139462905420206719093252189392023064441294777426845262828915328843) (166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1257078013438 : Int) * 166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 ≤ (-190782996812262926573078585870649865050988717164747802473026817522193203715099393661399836454434501731369784867565283708848822647101240445017683431158053230373900625442997 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-190782996812262926573078585870649865050988717164747802473026817522193203715099393661399836454434501731369784867565283708848822647101240445017683431158053230373900625442997 : Int) * 1099511627776 < ((-1257078013438 : Int)+1) * 166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))))) + ((q11EdgeS005G029082E0LogK : Rat) * L2.hi))) = N3.frac (-1257078013438) 1099511627776 := root129_rdn_cert (-1257078013438 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1257078013431 : Int)-1) * 166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 < (-190782996811345215925287040533090465139366395103002270736070147500374793559977435319973676553514135544051139462905420206719093252189392023064441294777426845262828915328843 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-190782996811345215925287040533090465139366395103002270736070147500374793559977435319973676553514135544051139462905420206719093252189392023064441294777426845262828915328843 : Int) * 1099511627776 ≤ (-1257078013431 : Int) * 166869614403229363888218301612544664010383673567468157267234725344843578678745993283877802794533341086851021783495379919691283632154292176119321853952000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))))) + ((q11EdgeS005G029082E0LogUp - q11EdgeS005G029082E0LogDown) / q11EdgeS005G029082E0LogDown)) + ((q11EdgeS005G029082E0LogK : Rat) * L2.lo))) = N3.frac (-1257078013431) 1099511627776 := root129_rup_cert (-1257078013431 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G029082E0LogPositive.lo = N3.frac (-628539006719) (549755813888) := by simp only [q11EdgeS005G029082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G029082E0LogPositive.hi = N3.frac (-1257078013431) (1099511627776) := by simp only [q11EdgeS005G029082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1257078013438 : Int) * 549755813888 = (-628539006719 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))))) + ((q11EdgeS005G029082E0LogK : Rat) * L2.hi))) = q11EdgeS005G029082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1257078013431 : Int) * 1099511627776 = (-1257078013431 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082E0LogY * q11EdgeS005G029082E0LogP6) / ((1 : Rat) - (q11EdgeS005G029082E0LogY ^ 2))))) + ((q11EdgeS005G029082E0LogUp - q11EdgeS005G029082E0LogDown) / q11EdgeS005G029082E0LogDown)) + ((q11EdgeS005G029082E0LogK : Rat) * L2.lo))) = q11EdgeS005G029082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G029082E0LogValue : QI := ⟨((-628539006719 : Rat) / 549755813888), ((-1257078013431 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082E0LogValue_exact : logI q11EdgeS005G029082E0LogArgument = q11EdgeS005G029082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082E0LogArgument q11EdgeS005G029082E0LogK q11EdgeS005G029082E0LogPositive q11EdgeS005G029082E0LogValue q11EdgeS005G029082E0LogK_exact q11EdgeS005G029082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E0LogArgument = N3.frac (1180438423157170744078736695308723121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (1180438423157170744078736695308723121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082E0LogPositive.lo = N3.frac (-628539006719) (549755813888) := by simp only [q11EdgeS005G029082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082E0LogPositive.hi = N3.frac (-1257078013431) (1099511627776) := by simp only [q11EdgeS005G029082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082E0LogValue.lo = N3.frac (-628539006719) (549755813888) := by simp only [q11EdgeS005G029082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082E0LogValue.hi = N3.frac (-1257078013431) (1099511627776) := by simp only [q11EdgeS005G029082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-628539006719 : Int) * 549755813888 = (-628539006719 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082E0LogPositive.lo = q11EdgeS005G029082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1257078013431 : Int) * 1099511627776 = (-1257078013431 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082E0LogPositive.hi = q11EdgeS005G029082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082E0AtanMagnitude : Rat := ((30535431762552761 : Rat) / 1086050648250000000)
def q11EdgeS005G029082E0AtanReduced : Rat := ((30535431762552761 : Rat) / 1086050648250000000)
def q11EdgeS005G029082E0AtanRatio : Rat := ((30535431762552761 : Rat) / 1086050648250000000)
def q11EdgeS005G029082E0AtanDown : Rat := ((60378713 : Rat) / 2147483648)
def q11EdgeS005G029082E0AtanUp : Rat := ((30913901057 : Rat) / 1099511627776)
def q11EdgeS005G029082E0AtanIndex : Nat := 0
theorem q11EdgeS005G029082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082E0AtanArgument = q11EdgeS005G029082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082E0AtanArgument = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1086050648250000000 ≤ (30535431762552761 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G029082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082E0AtanMagnitude = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30535431762552761 : Int) * 1086050648250000000 = (30535431762552761 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082E0AtanArgument = q11EdgeS005G029082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082E0AtanMagnitude = q11EdgeS005G029082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G029082E0AtanMagnitude = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (30535431762552761 : Int) * 1 ≤ (1 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082E0AtanReduced = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30535431762552761 : Int) * 1086050648250000000 = (30535431762552761 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082E0AtanMagnitude = q11EdgeS005G029082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082E0AtanIndex_exact : atIdx q11EdgeS005G029082E0AtanReduced = q11EdgeS005G029082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G029082E0AtanReduced = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (30535431762552761 : Int) * 8 < (1 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G029082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G029082E0AtanIndex]
theorem q11EdgeS005G029082E0AtanRatio_exact : (q11EdgeS005G029082E0AtanReduced - (q11EdgeS005G029082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082E0AtanReduced * ((q11EdgeS005G029082E0AtanIndex : Rat) / 4)) = q11EdgeS005G029082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G029082E0AtanReduced = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G029082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G029082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G029082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((30535431762552761 : Int) * 1 - (0 : Int) * 1086050648250000000) * (1086050648250000000 : Int) = (30535431762552761 : Int) * 1086050648250000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082E0AtanReduced - ((q11EdgeS005G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (30535431762552761) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30535431762552761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1086050648250000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082E0AtanReduced * ((q11EdgeS005G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082E0AtanReduced * ((q11EdgeS005G029082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (30535431762552761 : Int) * 1 * (1086050648250000000 : Int) = (30535431762552761 : Int) * 1086050648250000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082E0AtanReduced - ((q11EdgeS005G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082E0AtanReduced * ((q11EdgeS005G029082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30535431762552761) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082E0AtanRatio = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (30535431762552761 : Int) * 1086050648250000000 = (30535431762552761 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082E0AtanReduced - ((q11EdgeS005G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082E0AtanReduced * ((q11EdgeS005G029082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082E0AtanDown_exact : rdn q11EdgeS005G029082E0AtanRatio = q11EdgeS005G029082E0AtanDown := by
  have hBridge1 : q11EdgeS005G029082E0AtanRatio = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1086050648250000000 : Nat) := by decide +kernel
  have hInt3 : (30913901056 : Int) * 1086050648250000000 ≤ (30535431762552761 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (30535431762552761 : Int) * 1099511627776 < ((30913901056 : Int)+1) * 1086050648250000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082E0AtanRatio) = N3.frac (30913901056) 1099511627776 := root129_rdn_cert (30913901056 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30913901056 : Int) * 2147483648 = (60378713 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082E0AtanRatio) = q11EdgeS005G029082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082E0AtanUp_exact : rup q11EdgeS005G029082E0AtanRatio = q11EdgeS005G029082E0AtanUp := by
  have hBridge1 : q11EdgeS005G029082E0AtanRatio = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1086050648250000000 : Nat) := by decide +kernel
  have hInt3 : ((30913901057 : Int)-1) * 1086050648250000000 < (30535431762552761 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (30535431762552761 : Int) * 1099511627776 ≤ (30913901057 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082E0AtanRatio) = N3.frac (30913901057) 1099511627776 := root129_rup_cert (30913901057 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082E0AtanUp = N3.frac (30913901057) (1099511627776) := by simp only [q11EdgeS005G029082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30913901057 : Int) * 1099511627776 = (30913901057 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082E0AtanRatio) = q11EdgeS005G029082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082E0AtanH0 : Rat := ((7225825939131847120877783326615088175883401686475876941376370559641715003053930473326148918531637 : Rat) / (3465 * 2 ^ 310))
def q11EdgeS005G029082E0AtanH1 : Rat := ((522173692020660024978328110827912045645918290246372003954561224911800613894267 : Rat) / (3465 * 2 ^ 248))
def q11EdgeS005G029082E0AtanH2 : Rat := ((67930886924182251121493879580971008013160474051717506117077 : Rat) / (3465 * 2 ^ 186))
def q11EdgeS005G029082E0AtanH3 : Rat := ((2104203434609094382126540482595634766175 : Rat) / (693 * 2 ^ 124))
def q11EdgeS005G029082E0AtanH4 : Rat := ((50695735901849439623 : Rat) / 456556915824311402496)
def q11EdgeS005G029082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082E0AtanP1 : Rat := ((3645588983536369 : Rat) / 4611686018427387904)
def q11EdgeS005G029082E0AtanP2 : Rat := ((13290319036881736123733145704161 : Rat) / (1 * 2 ^ 124))
def q11EdgeS005G029082E0AtanP3 : Rat := ((48451040668539743018087900733973742486458131409 : Rat) / (1 * 2 ^ 186))
def q11EdgeS005G029082E0AtanP4 : Rat := ((176632580102101078076736414064241078648691552839135728532713921 : Rat) / (1 * 2 ^ 248))
def q11EdgeS005G029082E0AtanP5 : Rat := ((643929788153824945745756952854464564252929375509235622685315017065695576092849 : Rat) / (1 * 2 ^ 310))
def q11EdgeS005G029082E0AtanP6 : Rat := ((2347503341864492108063583198646592328849971260697318877025242503803256509824438569935912325281 : Rat) / (1 * 2 ^ 372))
theorem q11EdgeS005G029082E0AtanH6_exact : hsum (-q11EdgeS005G029082E0AtanDown ^ 2) 6 0 = q11EdgeS005G029082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge8 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (-3645588983536369) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3645588983536369) (4611686018427387904))
  have hBridge10 : q11EdgeS005G029082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082E0AtanH5_exact : hsum (-q11EdgeS005G029082E0AtanDown ^ 2) 5 1 = q11EdgeS005G029082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge8 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (-3645588983536369) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3645588983536369) (4611686018427387904))
  have hBridge10 : q11EdgeS005G029082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3645588983536369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4611686018427387904 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH6)) = q11EdgeS005G029082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E0AtanDown ^ 2) 5 0 q11EdgeS005G029082E0AtanH6 q11EdgeS005G029082E0AtanH5 q11EdgeS005G029082E0AtanH6_exact hBridge33
theorem q11EdgeS005G029082E0AtanH4_exact : hsum (-q11EdgeS005G029082E0AtanDown ^ 2) 4 2 = q11EdgeS005G029082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge8 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (-3645588983536369) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3645588983536369) (4611686018427387904))
  have hBridge10 : q11EdgeS005G029082E0AtanH4 = N3.frac (50695735901849439623) (456556915824311402496) := by simp only [q11EdgeS005G029082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50728546202701266944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3645588983536369 : Int) * (1 : Int) * (50728546202701266944 : Int) = (-3645588983536369 : Int) * 4611686018427387904 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH5) = N3.frac (-3645588983536369) (50728546202701266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50728546202701266944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (456556915824311402496 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 50728546202701266944 + (-3645588983536369 : Int) * 9) * (456556915824311402496 : Int) = (50695735901849439623 : Int) * 9 * 50728546202701266944 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH5)) = N3.frac (50695735901849439623) (456556915824311402496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (456556915824311402496 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (456556915824311402496 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (50695735901849439623 : Int) * 456556915824311402496 = (50695735901849439623 : Int) * 456556915824311402496 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH5)) = q11EdgeS005G029082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E0AtanDown ^ 2) 4 1 q11EdgeS005G029082E0AtanH5 q11EdgeS005G029082E0AtanH4 q11EdgeS005G029082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_865e678821e76529 : q11EdgeS005G029082E0AtanH3 = N3.frac (2104203434609094382126540482595634766175) (((693 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanH3_exact : hsum (-q11EdgeS005G029082E0AtanDown ^ 2) 3 3 = q11EdgeS005G029082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge8 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (-3645588983536369) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3645588983536369) (4611686018427387904))
  have hBridge10 : q11EdgeS005G029082E0AtanH3 = N3.frac (2104203434609094382126540482595634766175) (((693 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_865e678821e76529
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E0AtanH4 = N3.frac (50695735901849439623) (456556915824311402496) := by simp only [q11EdgeS005G029082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (456556915824311402496 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((99 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3645588983536369 : Int) * (50695735901849439623 : Int) * (((99 * 2 ^ 124 : Nat) : Int) : Int) = (-184815816316051507584271555490148887 : Int) * 4611686018427387904 * 456556915824311402496 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH4) = N3.frac (-184815816316051507584271555490148887) (((99 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 124 : Nat) : Int) + (-184815816316051507584271555490148887 : Int) * 7) * (((693 * 2 ^ 124 : Nat) : Int) : Int) = (2104203434609094382126540482595634766175 : Int) * 7 * ((99 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH4)) = N3.frac (2104203434609094382126540482595634766175) (((693 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2104203434609094382126540482595634766175 : Int) * ((693 * 2 ^ 124 : Nat) : Int) = (2104203434609094382126540482595634766175 : Int) * ((693 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH4)) = q11EdgeS005G029082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E0AtanDown ^ 2) 3 2 q11EdgeS005G029082E0AtanH4 q11EdgeS005G029082E0AtanH3 q11EdgeS005G029082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b7f685fb1a3716e2 : q11EdgeS005G029082E0AtanH2 = N3.frac (67930886924182251121493879580971008013160474051717506117077) (((3465 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanH2_exact : hsum (-q11EdgeS005G029082E0AtanDown ^ 2) 2 4 = q11EdgeS005G029082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge8 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (-3645588983536369) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3645588983536369) (4611686018427387904))
  have hBridge10 : q11EdgeS005G029082E0AtanH2 = N3.frac (67930886924182251121493879580971008013160474051717506117077) (((3465 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_b7f685fb1a3716e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E0AtanH3 = N3.frac (2104203434609094382126540482595634766175) (((693 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_865e678821e76529
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (((693 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3645588983536369 : Int) * (2104203434609094382126540482595634766175 : Int) * (((693 * 2 ^ 186 : Nat) : Int) : Int) = (-7671060860330304883105553439900979739568699073923518575 : Int) * 4611686018427387904 * ((693 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH3) = N3.frac (-7671060860330304883105553439900979739568699073923518575) (((693 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 186 : Nat) : Int) + (-7671060860330304883105553439900979739568699073923518575 : Int) * 5) * (((3465 * 2 ^ 186 : Nat) : Int) : Int) = (67930886924182251121493879580971008013160474051717506117077 : Int) * 5 * ((693 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH3)) = N3.frac (67930886924182251121493879580971008013160474051717506117077) (((3465 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (67930886924182251121493879580971008013160474051717506117077 : Int) * ((3465 * 2 ^ 186 : Nat) : Int) = (67930886924182251121493879580971008013160474051717506117077 : Int) * ((3465 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH3)) = q11EdgeS005G029082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E0AtanDown ^ 2) 2 3 q11EdgeS005G029082E0AtanH3 q11EdgeS005G029082E0AtanH2 q11EdgeS005G029082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2458a0c2fb102e73 : q11EdgeS005G029082E0AtanH1 = N3.frac (522173692020660024978328110827912045645918290246372003954561224911800613894267) (((3465 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanH1_exact : hsum (-q11EdgeS005G029082E0AtanDown ^ 2) 1 5 = q11EdgeS005G029082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge8 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (-3645588983536369) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3645588983536369) (4611686018427387904))
  have hBridge10 : q11EdgeS005G029082E0AtanH1 = N3.frac (522173692020660024978328110827912045645918290246372003954561224911800613894267) (((3465 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_2458a0c2fb102e73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E0AtanH2 = N3.frac (67930886924182251121493879580971008013160474051717506117077) (((3465 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_b7f685fb1a3716e2
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (((3465 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3645588983536369 : Int) * (67930886924182251121493879580971008013160474051717506117077 : Int) * (((3465 * 2 ^ 248 : Nat) : Int) : Int) = (-247648093012653592861294191754101113952148381811009582835296686401201473413 : Int) * 4611686018427387904 * ((3465 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH2) = N3.frac (-247648093012653592861294191754101113952148381811009582835296686401201473413) (((3465 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 248 : Nat) : Int) + (-247648093012653592861294191754101113952148381811009582835296686401201473413 : Int) * 3) * (((3465 * 2 ^ 248 : Nat) : Int) : Int) = (522173692020660024978328110827912045645918290246372003954561224911800613894267 : Int) * 3 * ((3465 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH2)) = N3.frac (522173692020660024978328110827912045645918290246372003954561224911800613894267) (((3465 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (522173692020660024978328110827912045645918290246372003954561224911800613894267 : Int) * ((3465 * 2 ^ 248 : Nat) : Int) = (522173692020660024978328110827912045645918290246372003954561224911800613894267 : Int) * ((3465 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH2)) = q11EdgeS005G029082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E0AtanDown ^ 2) 1 4 q11EdgeS005G029082E0AtanH2 q11EdgeS005G029082E0AtanH1 q11EdgeS005G029082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_60f0c2f78179bcb1 : q11EdgeS005G029082E0AtanH0 = N3.frac (7225825939131847120877783326615088175883401686475876941376370559641715003053930473326148918531637) (((3465 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanH0_exact : hsum (-q11EdgeS005G029082E0AtanDown ^ 2) 0 6 = q11EdgeS005G029082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge8 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (-3645588983536369) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3645588983536369) (4611686018427387904))
  have hBridge10 : q11EdgeS005G029082E0AtanH0 = N3.frac (7225825939131847120877783326615088175883401686475876941376370559641715003053930473326148918531637) (((3465 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_60f0c2f78179bcb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082E0AtanH1 = N3.frac (522173692020660024978328110827912045645918290246372003954561224911800613894267) (((3465 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_2458a0c2fb102e73
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (((3465 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3645588983536369 : Int) * (522173692020660024978328110827912045645918290246372003954561224911800613894267 : Int) * (((3465 * 2 ^ 310 : Nat) : Int) : Int) = (-1903630659123030976464927171531040032976409193851425680757537139526549514350294085534315096523 : Int) * 4611686018427387904 * ((3465 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH1) = N3.frac (-1903630659123030976464927171531040032976409193851425680757537139526549514350294085534315096523) (((3465 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 310 : Nat) : Int) + (-1903630659123030976464927171531040032976409193851425680757537139526549514350294085534315096523 : Int) * 1) * (((3465 * 2 ^ 310 : Nat) : Int) : Int) = (7225825939131847120877783326615088175883401686475876941376370559641715003053930473326148918531637 : Int) * 1 * ((3465 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH1)) = N3.frac (7225825939131847120877783326615088175883401686475876941376370559641715003053930473326148918531637) (((3465 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7225825939131847120877783326615088175883401686475876941376370559641715003053930473326148918531637 : Int) * ((3465 * 2 ^ 310 : Nat) : Int) = (7225825939131847120877783326615088175883401686475876941376370559641715003053930473326148918531637 : Int) * ((3465 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082E0AtanDown ^ 2)) * q11EdgeS005G029082E0AtanH1)) = q11EdgeS005G029082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082E0AtanDown ^ 2) 0 5 q11EdgeS005G029082E0AtanH1 q11EdgeS005G029082E0AtanH0 q11EdgeS005G029082E0AtanH1_exact hBridge33
theorem q11EdgeS005G029082E0AtanP0_exact : (q11EdgeS005G029082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G029082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082E0AtanP1_exact : (q11EdgeS005G029082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G029082E0AtanP1 = N3.frac (3645588983536369) (4611686018427387904) := by simp only [q11EdgeS005G029082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge10 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3645588983536369 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 1 * 4611686018427387904 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082E0AtanP0 * (q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3645588983536369 : Int) * 4611686018427387904 = (3645588983536369 : Int) * 4611686018427387904 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082E0AtanP0 * (q11EdgeS005G029082E0AtanDown ^ 2)) = q11EdgeS005G029082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0AtanDown ^ 2) 0 q11EdgeS005G029082E0AtanP0 q11EdgeS005G029082E0AtanP1 q11EdgeS005G029082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_095db9c2d313b832 : q11EdgeS005G029082E0AtanP2 = N3.frac (13290319036881736123733145704161) (((1 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanP2_exact : (q11EdgeS005G029082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G029082E0AtanP2 = N3.frac (13290319036881736123733145704161) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_095db9c2d313b832
  have hBridge2 : q11EdgeS005G029082E0AtanP1 = N3.frac (3645588983536369) (4611686018427387904) := by simp only [q11EdgeS005G029082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge10 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3645588983536369 : Int) * (3645588983536369 : Int) * (((1 * 2 ^ 124 : Nat) : Int) : Int) = (13290319036881736123733145704161 : Int) * 4611686018427387904 * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G029082E0AtanP1 * (q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (13290319036881736123733145704161) (((1 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13290319036881736123733145704161 : Int) * ((1 * 2 ^ 124 : Nat) : Int) = (13290319036881736123733145704161 : Int) * ((1 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E0AtanP1 * (q11EdgeS005G029082E0AtanDown ^ 2)) = q11EdgeS005G029082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0AtanDown ^ 2) 1 q11EdgeS005G029082E0AtanP1 q11EdgeS005G029082E0AtanP2 q11EdgeS005G029082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e8ccb9bf5ef904a : q11EdgeS005G029082E0AtanP3 = N3.frac (48451040668539743018087900733973742486458131409) (((1 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanP3_exact : (q11EdgeS005G029082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G029082E0AtanP3 = N3.frac (48451040668539743018087900733973742486458131409) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_0e8ccb9bf5ef904a
  have hBridge2 : q11EdgeS005G029082E0AtanP2 = N3.frac (13290319036881736123733145704161) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_095db9c2d313b832
  have hBridge3 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge10 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13290319036881736123733145704161 : Int) * (3645588983536369 : Int) * (((1 * 2 ^ 186 : Nat) : Int) : Int) = (48451040668539743018087900733973742486458131409 : Int) * ((1 * 2 ^ 124 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G029082E0AtanP2 * (q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (48451040668539743018087900733973742486458131409) (((1 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48451040668539743018087900733973742486458131409 : Int) * ((1 * 2 ^ 186 : Nat) : Int) = (48451040668539743018087900733973742486458131409 : Int) * ((1 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E0AtanP2 * (q11EdgeS005G029082E0AtanDown ^ 2)) = q11EdgeS005G029082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0AtanDown ^ 2) 2 q11EdgeS005G029082E0AtanP2 q11EdgeS005G029082E0AtanP3 q11EdgeS005G029082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2720f7d39ad2aa8 : q11EdgeS005G029082E0AtanP4 = N3.frac (176632580102101078076736414064241078648691552839135728532713921) (((1 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanP4_exact : (q11EdgeS005G029082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G029082E0AtanP4 = N3.frac (176632580102101078076736414064241078648691552839135728532713921) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_a2720f7d39ad2aa8
  have hBridge2 : q11EdgeS005G029082E0AtanP3 = N3.frac (48451040668539743018087900733973742486458131409) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_0e8ccb9bf5ef904a
  have hBridge3 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge10 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48451040668539743018087900733973742486458131409 : Int) * (3645588983536369 : Int) * (((1 * 2 ^ 248 : Nat) : Int) : Int) = (176632580102101078076736414064241078648691552839135728532713921 : Int) * ((1 * 2 ^ 186 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G029082E0AtanP3 * (q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (176632580102101078076736414064241078648691552839135728532713921) (((1 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176632580102101078076736414064241078648691552839135728532713921 : Int) * ((1 * 2 ^ 248 : Nat) : Int) = (176632580102101078076736414064241078648691552839135728532713921 : Int) * ((1 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E0AtanP3 * (q11EdgeS005G029082E0AtanDown ^ 2)) = q11EdgeS005G029082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0AtanDown ^ 2) 3 q11EdgeS005G029082E0AtanP3 q11EdgeS005G029082E0AtanP4 q11EdgeS005G029082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ac282bc8b8751bb : q11EdgeS005G029082E0AtanP5 = N3.frac (643929788153824945745756952854464564252929375509235622685315017065695576092849) (((1 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanP5_exact : (q11EdgeS005G029082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G029082E0AtanP5 = N3.frac (643929788153824945745756952854464564252929375509235622685315017065695576092849) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_3ac282bc8b8751bb
  have hBridge2 : q11EdgeS005G029082E0AtanP4 = N3.frac (176632580102101078076736414064241078648691552839135728532713921) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_a2720f7d39ad2aa8
  have hBridge3 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge10 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176632580102101078076736414064241078648691552839135728532713921 : Int) * (3645588983536369 : Int) * (((1 * 2 ^ 310 : Nat) : Int) : Int) = (643929788153824945745756952854464564252929375509235622685315017065695576092849 : Int) * ((1 * 2 ^ 248 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G029082E0AtanP4 * (q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (643929788153824945745756952854464564252929375509235622685315017065695576092849) (((1 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (643929788153824945745756952854464564252929375509235622685315017065695576092849 : Int) * ((1 * 2 ^ 310 : Nat) : Int) = (643929788153824945745756952854464564252929375509235622685315017065695576092849 : Int) * ((1 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E0AtanP4 * (q11EdgeS005G029082E0AtanDown ^ 2)) = q11EdgeS005G029082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0AtanDown ^ 2) 4 q11EdgeS005G029082E0AtanP4 q11EdgeS005G029082E0AtanP5 q11EdgeS005G029082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ade60aa5b826584c : q11EdgeS005G029082E0AtanP6 = N3.frac (2347503341864492108063583198646592328849971260697318877025242503803256509824438569935912325281) (((1 * 2 ^ 372 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanP6_exact : (q11EdgeS005G029082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G029082E0AtanP6 = N3.frac (2347503341864492108063583198646592328849971260697318877025242503803256509824438569935912325281) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_ade60aa5b826584c
  have hBridge2 : q11EdgeS005G029082E0AtanP5 = N3.frac (643929788153824945745756952854464564252929375509235622685315017065695576092849) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_3ac282bc8b8751bb
  have hBridge3 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60378713 : Int) * (60378713 : Int) * (4611686018427387904 : Int) = (3645588983536369 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) = N3.frac (3645588983536369) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082E0AtanDown ^ 2) = (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanDown) := pow_two q11EdgeS005G029082E0AtanDown
  have hBridge10 : (q11EdgeS005G029082E0AtanDown ^ 2) = N3.frac (3645588983536369) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (643929788153824945745756952854464564252929375509235622685315017065695576092849 : Int) * (3645588983536369 : Int) * (((1 * 2 ^ 372 : Nat) : Int) : Int) = (2347503341864492108063583198646592328849971260697318877025242503803256509824438569935912325281 : Int) * ((1 * 2 ^ 310 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G029082E0AtanP5 * (q11EdgeS005G029082E0AtanDown ^ 2)) = N3.frac (2347503341864492108063583198646592328849971260697318877025242503803256509824438569935912325281) (((1 * 2 ^ 372 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2347503341864492108063583198646592328849971260697318877025242503803256509824438569935912325281 : Int) * ((1 * 2 ^ 372 : Nat) : Int) = (2347503341864492108063583198646592328849971260697318877025242503803256509824438569935912325281 : Int) * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082E0AtanP5 * (q11EdgeS005G029082E0AtanDown ^ 2)) = q11EdgeS005G029082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082E0AtanDown ^ 2) 5 q11EdgeS005G029082E0AtanP5 q11EdgeS005G029082E0AtanP6 q11EdgeS005G029082E0AtanP5_exact hBridge19
def q11EdgeS005G029082E0AtanSeries : QI := ⟨((26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Rat) / (45045 * 2 ^ 403)), ((26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Rat) / (45045 * 2 ^ 403))⟩
def q11EdgeS005G029082E0AtanShifted : QI := ⟨((26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Rat) / (45045 * 2 ^ 403)), ((26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Rat) / (45045 * 2 ^ 403))⟩
def q11EdgeS005G029082E0AtanPositive : QI := ⟨((26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Rat) / (45045 * 2 ^ 403)), ((26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Rat) / (45045 * 2 ^ 403))⟩
def q11EdgeS005G029082E0AtanValue : QI := ⟨((15452879495 : Rat) / 549755813888), ((1931609937 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_8434541e3c64498d : q11EdgeS005G029082E0AtanSeries.lo = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a4f87105544c0e9 : q11EdgeS005G029082E0AtanSeries.hi = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanSeries_exact : atser q11EdgeS005G029082E0AtanRatio = q11EdgeS005G029082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082E0AtanRatio q11EdgeS005G029082E0AtanDown q11EdgeS005G029082E0AtanUp q11EdgeS005G029082E0AtanH0 q11EdgeS005G029082E0AtanP6 q11EdgeS005G029082E0AtanSeries
    q11EdgeS005G029082E0AtanDown_exact q11EdgeS005G029082E0AtanUp_exact q11EdgeS005G029082E0AtanH0_exact q11EdgeS005G029082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E0AtanDown = N3.frac (60378713) (2147483648) := by simp only [q11EdgeS005G029082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082E0AtanUp = N3.frac (30913901057) (1099511627776) := by simp only [q11EdgeS005G029082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082E0AtanH0 = N3.frac (7225825939131847120877783326615088175883401686475876941376370559641715003053930473326148918531637) (((3465 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_60f0c2f78179bcb1
  have hBridge7 : q11EdgeS005G029082E0AtanP6 = N3.frac (2347503341864492108063583198646592328849971260697318877025242503803256509824438569935912325281) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_ade60aa5b826584c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (2147483648 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 2147483648 ≤ (60378713 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (60378713 : Int) * (7225825939131847120877783326615088175883401686475876941376370559641715003053930473326148918531637 : Int) * (((3465 * 2 ^ 341 : Nat) : Int) : Int) = (436286070566797266471355987553877670441357431891442955266681703002256492997187391570913700947282091843181 : Int) * 2147483648 * ((3465 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanH0) = N3.frac (436286070566797266471355987553877670441357431891442955266681703002256492997187391570913700947282091843181) (((3465 * 2 ^ 341 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60378713 : Int) * (2347503341864492108063583198646592328849971260697318877025242503803256509824438569935912325281 : Int) * (((1 * 2 ^ 403 : Nat) : Int) : Int) = (141739230544977053883536075702704586651634034807891596345389410892538233272071456800290878681304143353 : Int) * 2147483648 * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanP6) = N3.frac (141739230544977053883536075702704586651634034807891596345389410892538233272071456800290878681304143353) (((1 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (141739230544977053883536075702704586651634034807891596345389410892538233272071456800290878681304143353 : Int) * 1 * (((13 * 2 ^ 403 : Nat) : Int) : Int) = (141739230544977053883536075702704586651634034807891596345389410892538233272071456800290878681304143353 : Int) * ((1 * 2 ^ 403 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanP6) / (13 : Rat)) = N3.frac (141739230544977053883536075702704586651634034807891596345389410892538233272071456800290878681304143353) (((13 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((436286070566797266471355987553877670441357431891442955266681703002256492997187391570913700947282091843181 : Int) * ((13 * 2 ^ 403 : Nat) : Int) - (141739230544977053883536075702704586651634034807891596345389410892538233272071456800290878681304143353 : Int) * ((3465 * 2 ^ 341 : Nat) : Int)) * (((45045 * 2 ^ 403 : Nat) : Int) : Int) = (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * ((3465 * 2 ^ 341 : Nat) : Int) * ((13 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanH0) - ((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanP6) / (13 : Rat))) = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((436286070566797266471355987553877670441357431891442955266681703002256492997187391570913700947282091843181 : Int) * ((13 * 2 ^ 403 : Nat) : Int) + (141739230544977053883536075702704586651634034807891596345389410892538233272071456800290878681304143353 : Int) * ((3465 * 2 ^ 341 : Nat) : Int)) * (((45045 * 2 ^ 403 : Nat) : Int) : Int) = (26156186831677807815407784787006331309905636191384232011673118335935405070056450227739765753472872874693515757577776972392257 : Int) * ((3465 * 2 ^ 341 : Nat) : Int) * ((13 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanH0) + ((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanP6) / (13 : Rat))) = N3.frac (26156186831677807815407784787006331309905636191384232011673118335935405070056450227739765753472872874693515757577776972392257) (((45045 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((30913901057 : Int) * 2147483648 - (60378713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082E0AtanUp - q11EdgeS005G029082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((26156186831677807815407784787006331309905636191384232011673118335935405070056450227739765753472872874693515757577776972392257 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 403 : Nat) : Int)) * (((45045 * 2 ^ 403 : Nat) : Int) : Int) = (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanH0) + ((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G029082E0AtanUp - q11EdgeS005G029082E0AtanDown)) = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082E0AtanSeries.lo = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_8434541e3c64498d
  have hBridge52 : q11EdgeS005G029082E0AtanSeries.hi = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_9a4f87105544c0e9
  have hInt53 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) = (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanH0) - ((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanP6) / (13 : Rat))) = q11EdgeS005G029082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) = (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanH0) + ((q11EdgeS005G029082E0AtanDown * q11EdgeS005G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G029082E0AtanUp - q11EdgeS005G029082E0AtanDown)) = q11EdgeS005G029082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_69eef99bbd02191a : q11EdgeS005G029082E0AtanShifted.lo = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98bb1bfcba8e550a : q11EdgeS005G029082E0AtanShifted.hi = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanShifted_exact : atanS q11EdgeS005G029082E0AtanReduced = q11EdgeS005G029082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082E0AtanReduced q11EdgeS005G029082E0AtanRatio q11EdgeS005G029082E0AtanIndex q11EdgeS005G029082E0AtanSeries q11EdgeS005G029082E0AtanShifted
    q11EdgeS005G029082E0AtanIndex_exact q11EdgeS005G029082E0AtanRatio_exact q11EdgeS005G029082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E0AtanSeries.lo = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_8434541e3c64498d
  have hBridge5 : q11EdgeS005G029082E0AtanSeries.hi = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_9a4f87105544c0e9
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) + (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * 1) * (((45045 * 2 ^ 403 : Nat) : Int) : Int) = (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * 1 * ((45045 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G029082E0AtanSeries.lo) = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) + (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * 1) * (((45045 * 2 ^ 403 : Nat) : Int) : Int) = (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * 1 * ((45045 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G029082E0AtanSeries.hi) = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G029082E0AtanShifted.lo = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_69eef99bbd02191a
  have hBridge17 : q11EdgeS005G029082E0AtanShifted.hi = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_98bb1bfcba8e550a
  have hInt18 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) = (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G029082E0AtanSeries.lo) = q11EdgeS005G029082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) = (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G029082E0AtanSeries.hi) = q11EdgeS005G029082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G029082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0b1413e01e89813d : q11EdgeS005G029082E0AtanPositive.lo = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6662b1ee422caa18 : q11EdgeS005G029082E0AtanPositive.hi = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082E0AtanPositive_exact : atanP q11EdgeS005G029082E0AtanMagnitude = q11EdgeS005G029082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082E0AtanMagnitude q11EdgeS005G029082E0AtanReduced q11EdgeS005G029082E0AtanShifted q11EdgeS005G029082E0AtanPositive
    q11EdgeS005G029082E0AtanReduced_exact q11EdgeS005G029082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E0AtanMagnitude = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (30535431762552761 : Int) * 1 ≤ (1 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082E0AtanShifted.lo = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_69eef99bbd02191a
  have hBridge10 : q11EdgeS005G029082E0AtanShifted.hi = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_98bb1bfcba8e550a
  have hBridge11 : q11EdgeS005G029082E0AtanPositive.lo = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_0b1413e01e89813d
  have hBridge12 : q11EdgeS005G029082E0AtanPositive.hi = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_6662b1ee422caa18
  have hInt13 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) = (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G029082E0AtanShifted.lo = q11EdgeS005G029082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) = (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G029082E0AtanShifted.hi = q11EdgeS005G029082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G029082E0AtanValue_exact : atanI q11EdgeS005G029082E0AtanArgument = q11EdgeS005G029082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082E0AtanArgument q11EdgeS005G029082E0AtanMagnitude q11EdgeS005G029082E0AtanPositive q11EdgeS005G029082E0AtanValue
    q11EdgeS005G029082E0AtanMagnitude_exact q11EdgeS005G029082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E0AtanArgument = N3.frac (30535431762552761) (1086050648250000000) := by simp only [q11EdgeS005G029082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1086050648250000000 ≤ (30535431762552761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G029082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082E0AtanPositive.lo = N3.frac (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_0b1413e01e89813d
  have hBridge10 : q11EdgeS005G029082E0AtanPositive.hi = N3.frac (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617) (((45045 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_6662b1ee422caa18
  have hInt11 : 0 < ((45045 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (30905758990 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) ≤ (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 173046182137733358307955400340324013297073787166721814623150682767253030157411741307356240282287851330726276010003080509652992 rfl
  have hInt13 : (26156186831677807814425531919329640326492731186764489226177294474716716307382901610254475796897417679067499968316339258955967 : Int) * 1099511627776 < ((30905758990 : Int)+1) * ((45045 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 757493383929665021060451632482681345736378992337217170460505722955734746912577151589382759225742617605515791042096206203322367 rfl
  have hBridge14 : (rdn q11EdgeS005G029082E0AtanPositive.lo) = N3.frac (30905758990) 1099511627776 := root129_rdn_cert (30905758990 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((30905758992 : Int)-1) * ((45045 * 2 ^ 403 : Nat) : Int) < (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 173046183217731807734797838805989410851383977153667511521892683326765820266937277196979336993204987115047037136373724880044031 rfl
  have hInt17 : (26156186832524128620536163329008584537764641682569332974997720484543484444557797072030066052159451445751451007402365060343617 : Int) * 1099511627776 ≤ (30905758992 : Int) * ((45045 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 757493382849666571633609194017015948182068802350271473561763722396221956803051615699759662514825481821195029915725561832931328 rfl
  have hBridge18 : (rup q11EdgeS005G029082E0AtanPositive.hi) = N3.frac (30905758992) 1099511627776 := root129_rup_cert (30905758992 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G029082E0AtanValue.lo = N3.frac (15452879495) (549755813888) := by simp only [q11EdgeS005G029082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G029082E0AtanValue.hi = N3.frac (1931609937) (68719476736) := by simp only [q11EdgeS005G029082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (30905758990 : Int) * 549755813888 = (15452879495 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G029082E0AtanPositive.lo) = q11EdgeS005G029082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (30905758992 : Int) * 68719476736 = (1931609937 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G029082E0AtanPositive.hi) = q11EdgeS005G029082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G029082E0 : EV := ⟨⟨((-9978125919 : Rat) / 1099511627776), ((-9978125917 : Rat) / 1099511627776)⟩, ⟨((-628539006719 : Rat) / 1099511627776), ((-1257078013431 : Rat) / 2199023255552)⟩, ⟨((15452879495 : Rat) / 549755813888), ((1931609937 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G029082E0AtU_exact : edge q11EdgeS005G029082E0U q11EdgeS005G029082Y = q11EdgeS005G029082E0 := by
  refine q11Edge082_exact q11EdgeS005G029082E0U q11EdgeS005G029082Y q11EdgeS005G029082E0LogArgument q11EdgeS005G029082E0AtanArgument q11EdgeS005G029082E0LogValue q11EdgeS005G029082E0AtanValue q11EdgeS005G029082E0
    q11EdgeS005G029082E0LogArgument_exact q11EdgeS005G029082E0AtanArgument_exact q11EdgeS005G029082E0LogValue_exact q11EdgeS005G029082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082E0U = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1924364635402445000 ≤ (30535431762552761 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G029082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082E0LogValue.lo = N3.frac (-628539006719) (549755813888) := by simp only [q11EdgeS005G029082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082E0LogValue.hi = N3.frac (-1257078013431) (1099511627776) := by simp only [q11EdgeS005G029082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-628539006719 : Int) * (1099511627776 : Int) = (-628539006719 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.lo) = N3.frac (-628539006719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1257078013431 : Int) * (2199023255552 : Int) = (-1257078013431 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.hi) = N3.frac (-1257078013431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082E0AtanValue.lo = N3.frac (15452879495) (549755813888) := by simp only [q11EdgeS005G029082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082E0AtanValue.hi = N3.frac (1931609937) (68719476736) := by simp only [q11EdgeS005G029082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-628539006719 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1728050634495 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1728050634495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (30535431762552761 : Int) * (-1728050634495 : Int) * (423172258541182211760062464000 : Int) = (-10553354446371614965392818139 : Int) * 1924364635402445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.lo) - (1 : Rat))) = N3.frac (-10553354446371614965392818139) (423172258541182211760062464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (15452879495 : Int) * (13224133079411944117501952 : Int) = (209782622410923532921875 : Int) * 384872927080489 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082E0AtanValue.lo) = N3.frac (209782622410923532921875) (13224133079411944117501952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13224133079411944117501952 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (423172258541182211760062464000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-10553354446371614965392818139 : Int) * 13224133079411944117501952 + (209782622410923532921875 : Int) * 423172258541182211760062464000) * (423172258541182211760062464000 : Int) = (-3840310529222061911892818139 : Int) * 423172258541182211760062464000 * 13224133079411944117501952 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E0AtanValue.lo)) = N3.frac (-3840310529222061911892818139) (423172258541182211760062464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1257078013431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3456101268983 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.hi) - (1 : Rat)) = N3.frac (-3456101268983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (30535431762552761 : Int) * (-3456101268983 : Int) * (4231722585411822117600624640000 : Int) = (-105533544463502401631590312063 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.hi) - (1 : Rat))) = N3.frac (-105533544463502401631590312063) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1653016634926493014687744 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (1931609937 : Int) * (1653016634926493014687744 : Int) = (26222827803062395753125 : Int) * 384872927080489 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082E0AtanValue.hi) = N3.frac (26222827803062395753125) (1653016634926493014687744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1653016634926493014687744 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-105533544463502401631590312063 : Int) * 1653016634926493014687744 + (26222827803062395753125 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (-38403105287662668503590312063 : Int) * 4231722585411822117600624640000 * 1653016634926493014687744 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E0AtanValue.hi)) = N3.frac (-38403105287662668503590312063) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (423172258541182211760062464000 : Nat) := by decide +kernel
  have hInt79 : (-9978125919 : Int) * 423172258541182211760062464000 ≤ (-3840310529222061911892818139 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-3840310529222061911892818139 : Int) * 1099511627776 < ((-9978125919 : Int)+1) * 423172258541182211760062464000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E0AtanValue.lo))) = N3.frac (-9978125919) 1099511627776 := root129_rdn_cert (-9978125919 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt83 : ((-9978125917 : Int)-1) * 4231722585411822117600624640000 < (-38403105287662668503590312063 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-38403105287662668503590312063 : Int) * 1099511627776 ≤ (-9978125917 : Int) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E0AtanValue.hi))) = N3.frac (-9978125917) 1099511627776 := root129_rup_cert (-9978125917 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082E0.g.lo = N3.frac (-9978125919) (1099511627776) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-9978125919 : Int) * 1099511627776 = (-9978125919 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E0AtanValue.lo))) = q11EdgeS005G029082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082E0.g.hi = N3.frac (-9978125917) (1099511627776) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-9978125917 : Int) * 1099511627776 = (-9978125917 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082E0AtanValue.hi))) = q11EdgeS005G029082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082E0.l.lo = N3.frac (-628539006719) (1099511627776) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-628539006719 : Int) * 1099511627776 = (-628539006719 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.lo) = q11EdgeS005G029082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082E0.l.hi = N3.frac (-1257078013431) (2199023255552) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1257078013431 : Int) * 2199023255552 = (-1257078013431 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082E0LogValue.hi) = q11EdgeS005G029082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082E0.a.lo = N3.frac (15452879495) (549755813888) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (15452879495 : Int) * 549755813888 = (15452879495 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082E0AtanValue.lo = q11EdgeS005G029082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082E0.a.hi = N3.frac (1931609937) (68719476736) := by simp only [q11EdgeS005G029082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1931609937 : Int) * 68719476736 = (1931609937 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082E0AtanValue.hi = q11EdgeS005G029082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082E0_exact : edge (q11EdgeS005G029082X) q11EdgeS005G029082Y = q11EdgeS005G029082E0 := by
  rw [q11EdgeS005G029082E0U_exact]
  exact q11EdgeS005G029082E0AtU_exact

end Li2Lean.P0.Q11Data
end
