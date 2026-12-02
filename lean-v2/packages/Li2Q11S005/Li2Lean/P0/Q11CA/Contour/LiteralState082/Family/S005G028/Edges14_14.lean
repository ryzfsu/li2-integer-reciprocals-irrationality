/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G028.Coordinates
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

def q11EdgeS005G028082E0U : Rat := ((775455904310786825089 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082E0LogArgument : Rat := ((98035457127538140021023574201560900679857921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082E0AtanArgument : Rat := ((775455904310786825089 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082E0U_exact : q11EdgeS005G028082X = q11EdgeS005G028082E0U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E0U = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (775455904310786825089 : Int) * 16113808892737770805000 = (775455904310786825089 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082X = q11EdgeS005G028082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G028082E0LogArgument_exact : q11EdgeS005G028082E0U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082E0LogArgument := by
  have hBridge1 : q11EdgeS005G028082E0U = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (775455904310786825089 : Int) * (775455904310786825089 : Int) * (259654837031674863180278301880710348025000000 : Int) = (601331859530460172897949201560900679857921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E0U * q11EdgeS005G028082E0U) = N3.frac (601331859530460172897949201560900679857921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0U ^ 2) = (q11EdgeS005G028082E0U * q11EdgeS005G028082E0U) := pow_two q11EdgeS005G028082E0U
  have hBridge8 : (q11EdgeS005G028082E0U ^ 2) = N3.frac (601331859530460172897949201560900679857921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1974174513745000000 : Int) * (1974174513745000000 : Int) * (10386193481266994527211132075228413921 : Int) = (3897365010720307193925025000000000000 : Int) * 3222761778547554161 * 3222761778547554161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G028082Y * q11EdgeS005G028082Y) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G028082Y ^ 2) = (q11EdgeS005G028082Y * q11EdgeS005G028082Y) := pow_two q11EdgeS005G028082Y
  have hBridge16 : (q11EdgeS005G028082Y ^ 2) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := hBridge15.trans hBridge14
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((601331859530460172897949201560900679857921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (98035457127538140021023574201560900679857921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082E0U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (98035457127538140021023574201560900679857921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082E0LogArgument = N3.frac (98035457127538140021023574201560900679857921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (98035457127538140021023574201560900679857921 : Int) * 259654837031674863180278301880710348025000000 = (98035457127538140021023574201560900679857921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082E0U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082E0AtanArgument_exact : q11EdgeS005G028082E0U / q11EdgeS005G028082Y = q11EdgeS005G028082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G028082E0U = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (775455904310786825089 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (775455904310786825089 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E0U / q11EdgeS005G028082Y) = N3.frac (775455904310786825089) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082E0AtanArgument = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (775455904310786825089 : Int) * 9870872568725000000000 = (775455904310786825089 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082E0U / q11EdgeS005G028082Y) = q11EdgeS005G028082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082E0LogK : Int := -1
def q11EdgeS005G028082E0LogDown : Rat := ((830264718179 : Rat) / 1099511627776)
def q11EdgeS005G028082E0LogUp : Rat := ((207566179545 : Rat) / 274877906944)
def q11EdgeS005G028082E0LogY : Rat := ((-269246909597 : Rat) / 1929776345955)
theorem q11EdgeS005G028082E0LogK_exact : logRed q11EdgeS005G028082E0LogArgument = q11EdgeS005G028082E0LogK := by
  have hBridge1 : q11EdgeS005G028082E0LogArgument = N3.frac (98035457127538140021023574201560900679857921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (55468448244537574952093398655901224066540481 : Int) * 98035457127538140021023574201560900679857921 + (-20942705100252279584476042005686076703962923 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082E0LogArgument.num = (98035457127538140021023574201560900679857921 : Int) ∧ q11EdgeS005G028082E0LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (55468448244537574952093398655901224066540481) (-20942705100252279584476042005686076703962923) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 98035457127538140021023574201560900679857921 := by decide +kernel
  have hInt6 : (98035457127538140021023574201560900679857921 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 98035457127538140021023574201560900679857921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98035457127538140021023574201560900679857921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (98035457127538140021023574201560900679857921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082E0LogArgument / pow2z (-1 : Int)) = N3.frac (98035457127538140021023574201560900679857921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (129827418515837431590139150940355174012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (98035457127538140021023574201560900679857921 : Int) * 3 ≤ (4 : Int) * 129827418515837431590139150940355174012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082E0LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (129827418515837431590139150940355174012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 129827418515837431590139150940355174012500000 ≤ (98035457127538140021023574201560900679857921 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082E0LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (146 : Int) - 147 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082E0LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 98035457127538140021023574201560900679857921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G028082E0LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G028082E0LogDown_exact : rdn (q11EdgeS005G028082E0LogArgument / pow2z q11EdgeS005G028082E0LogK) = q11EdgeS005G028082E0LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G028082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G028082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G028082E0LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G028082E0LogArgument = N3.frac (98035457127538140021023574201560900679857921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (98035457127538140021023574201560900679857921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (98035457127538140021023574201560900679857921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082E0LogArgument / pow2z q11EdgeS005G028082E0LogK) = N3.frac (98035457127538140021023574201560900679857921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (129827418515837431590139150940355174012500000 : Nat) := by decide +kernel
  have hInt18 : (830264718179 : Int) * 129827418515837431590139150940355174012500000 ≤ (98035457127538140021023574201560900679857921 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (98035457127538140021023574201560900679857921 : Int) * 1099511627776 < ((830264718179 : Int)+1) * 129827418515837431590139150940355174012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G028082E0LogArgument / pow2z q11EdgeS005G028082E0LogK)) = N3.frac (830264718179) 1099511627776 := root129_rdn_cert (830264718179 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082E0LogDown = N3.frac (830264718179) (1099511627776) := by simp only [q11EdgeS005G028082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (830264718179 : Int) * 1099511627776 = (830264718179 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G028082E0LogArgument / pow2z q11EdgeS005G028082E0LogK)) = q11EdgeS005G028082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G028082E0LogUp_exact : rup (q11EdgeS005G028082E0LogArgument / pow2z q11EdgeS005G028082E0LogK) = q11EdgeS005G028082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G028082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G028082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G028082E0LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G028082E0LogArgument = N3.frac (98035457127538140021023574201560900679857921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98035457127538140021023574201560900679857921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (98035457127538140021023574201560900679857921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082E0LogArgument / pow2z q11EdgeS005G028082E0LogK) = N3.frac (98035457127538140021023574201560900679857921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (129827418515837431590139150940355174012500000 : Nat) := by decide +kernel
  have hInt25 : ((830264718180 : Int)-1) * 129827418515837431590139150940355174012500000 < (98035457127538140021023574201560900679857921 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (98035457127538140021023574201560900679857921 : Int) * 1099511627776 ≤ (830264718180 : Int) * 129827418515837431590139150940355174012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G028082E0LogArgument / pow2z q11EdgeS005G028082E0LogK)) = N3.frac (830264718180) 1099511627776 := root129_rup_cert (830264718180 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G028082E0LogUp = N3.frac (207566179545) (274877906944) := by simp only [q11EdgeS005G028082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (830264718180 : Int) * 274877906944 = (207566179545 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G028082E0LogArgument / pow2z q11EdgeS005G028082E0LogK)) = q11EdgeS005G028082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G028082E0LogY_exact : logCoordinate q11EdgeS005G028082E0LogDown = q11EdgeS005G028082E0LogY := by
  have hBridge1 : q11EdgeS005G028082E0LogDown = N3.frac (830264718179) (1099511627776) := by simp only [q11EdgeS005G028082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((830264718179 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-269246909597 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082E0LogDown - (1 : Rat)) = N3.frac (-269246909597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((830264718179 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1929776345955 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082E0LogDown + (1 : Rat)) = N3.frac (1929776345955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-269246909597 : Int) * 1099511627776 * (1929776345955 : Int) = (-269246909597 : Int) * 1099511627776 * (1929776345955 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082E0LogDown - (1 : Rat)) / (q11EdgeS005G028082E0LogDown + (1 : Rat))) = N3.frac (-269246909597) (1929776345955) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082E0LogDown = ((q11EdgeS005G028082E0LogDown - (1 : Rat)) / (q11EdgeS005G028082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082E0LogDown = N3.frac (-269246909597) (1929776345955) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-269246909597 : Int) * 1929776345955 = (-269246909597 : Int) * 1929776345955 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082E0LogDown = q11EdgeS005G028082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082E0LogH0 : Rat := ((55514014473832727791591483927559315050376401728812975770745867982399323227782565313768645103968649463460980844352150377756668 : Rat) / 55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125)
def q11EdgeS005G028082E0LogH1 : Rat := ((4995042658991773103411284115326177599348643031470817510458972240159559674337967186002067520838276527 : Rat) / 14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125)
def q11EdgeS005G028082E0LogH2 : Rat := ((806587156629938831035739814531287913313104748394784346518232615629914703328 : Rat) / 3976789448510119206138754536361311999932439081792509923834149930537052453125)
def q11EdgeS005G028082E0LogH3 : Rat := ((154899476879833052961189677188014238168755412385767 : Rat) / 1067870625448147855785577420018719086969129106748125)
def q11EdgeS005G028082E0LogH4 : Rat := ((4624094364936618456644884 : Rat) / 40964404199481750293482275)
def q11EdgeS005G028082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082E0LogP1 : Rat := ((72493898327535090702409 : Rat) / 3724036745407431844862025)
def q11EdgeS005G028082E0LogP2 : Rat := ((5255365294722995020881608441999290556998403281 : Rat) / 13868449681144777347864641818424923207391287100625)
def q11EdgeS005G028082E0LogP3 : Rat := ((380981917349705287779687773005329195728832550274581167349321740203929 : Rat) / 51646616214417132547256552420276779219901806257045583426417531565416265625)
def q11EdgeS005G028082E0LogP4 : Rat := ((27618864380978912317474742378180564558830800110256419130350670769409568918562237583511564961 : Rat) / 192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625)
def q11EdgeS005G028082E0LogP5 : Rat := ((2002199146356665659815418836525314412279596590594206182369519868571388596355637865103544924138333662338756322691049 : Rat) / 716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625)
def q11EdgeS005G028082E0LogP6 : Rat := ((145147221347457670968978031143136578876029695568888487854531008684830524383878799813432157900566781643760417467256963789387266274507037041 : Rat) / 2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625)
theorem q11EdgeS005G028082E0LogH6_exact : hsum (q11EdgeS005G028082E0LogY ^ 2) 6 0 = q11EdgeS005G028082E0LogH6 := by
  have hBridge1 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge8 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082E0LogH5_exact : hsum (q11EdgeS005G028082E0LogY ^ 2) 5 1 = q11EdgeS005G028082E0LogH5 := by
  have hBridge1 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge8 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72493898327535090702409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3724036745407431844862025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH6)) = q11EdgeS005G028082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 5 0 q11EdgeS005G028082E0LogH6 q11EdgeS005G028082E0LogH5 q11EdgeS005G028082E0LogH6_exact hBridge32
theorem q11EdgeS005G028082E0LogH4_exact : hsum (q11EdgeS005G028082E0LogY ^ 2) 4 2 = q11EdgeS005G028082E0LogH4 := by
  have hBridge1 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge8 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E0LogH4 = N3.frac (4624094364936618456644884) (40964404199481750293482275) := by simp only [q11EdgeS005G028082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40964404199481750293482275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72493898327535090702409 : Int) * (1 : Int) * (40964404199481750293482275 : Int) = (72493898327535090702409 : Int) * 3724036745407431844862025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH5) = N3.frac (72493898327535090702409) (40964404199481750293482275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40964404199481750293482275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40964404199481750293482275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40964404199481750293482275 + (72493898327535090702409 : Int) * 9) * (40964404199481750293482275 : Int) = (4624094364936618456644884 : Int) * 9 * 40964404199481750293482275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH5)) = N3.frac (4624094364936618456644884) (40964404199481750293482275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40964404199481750293482275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40964404199481750293482275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4624094364936618456644884 : Int) * 40964404199481750293482275 = (4624094364936618456644884 : Int) * 40964404199481750293482275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH5)) = q11EdgeS005G028082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 4 1 q11EdgeS005G028082E0LogH5 q11EdgeS005G028082E0LogH4 q11EdgeS005G028082E0LogH5_exact hBridge32
theorem q11EdgeS005G028082E0LogH3_exact : hsum (q11EdgeS005G028082E0LogY ^ 2) 3 3 = q11EdgeS005G028082E0LogH3 := by
  have hBridge1 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge8 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E0LogH3 = N3.frac (154899476879833052961189677188014238168755412385767) (1067870625448147855785577420018719086969129106748125) := by simp only [q11EdgeS005G028082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E0LogH4 = N3.frac (4624094364936618456644884) (40964404199481750293482275) := by simp only [q11EdgeS005G028082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40964404199481750293482275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (152552946492592550826511060002674155281304158106875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72493898327535090702409 : Int) * (4624094364936618456644884 : Int) * (152552946492592550826511060002674155281304158106875 : Int) = (335218626748643162096945312191440412493036325556 : Int) * 3724036745407431844862025 * 40964404199481750293482275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH4) = N3.frac (335218626748643162096945312191440412493036325556) (152552946492592550826511060002674155281304158106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (152552946492592550826511060002674155281304158106875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1067870625448147855785577420018719086969129106748125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 152552946492592550826511060002674155281304158106875 + (335218626748643162096945312191440412493036325556 : Int) * 7) * (1067870625448147855785577420018719086969129106748125 : Int) = (154899476879833052961189677188014238168755412385767 : Int) * 7 * 152552946492592550826511060002674155281304158106875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH4)) = N3.frac (154899476879833052961189677188014238168755412385767) (1067870625448147855785577420018719086969129106748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1067870625448147855785577420018719086969129106748125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1067870625448147855785577420018719086969129106748125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (154899476879833052961189677188014238168755412385767 : Int) * 1067870625448147855785577420018719086969129106748125 = (154899476879833052961189677188014238168755412385767 : Int) * 1067870625448147855785577420018719086969129106748125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH4)) = q11EdgeS005G028082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 3 2 q11EdgeS005G028082E0LogH4 q11EdgeS005G028082E0LogH3 q11EdgeS005G028082E0LogH4_exact hBridge32
theorem q11EdgeS005G028082E0LogH2_exact : hsum (q11EdgeS005G028082E0LogY ^ 2) 2 4 = q11EdgeS005G028082E0LogH2 := by
  have hBridge1 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge8 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E0LogH2 = N3.frac (806587156629938831035739814531287913313104748394784346518232615629914703328) (3976789448510119206138754536361311999932439081792509923834149930537052453125) := by simp only [q11EdgeS005G028082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E0LogH3 = N3.frac (154899476879833052961189677188014238168755412385767) (1067870625448147855785577420018719086969129106748125) := by simp only [q11EdgeS005G028082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1067870625448147855785577420018719086969129106748125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3976789448510119206138754536361311999932439081792509923834149930537052453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72493898327535090702409 : Int) * (154899476879833052961189677188014238168755412385767 : Int) * (3976789448510119206138754536361311999932439081792509923834149930537052453125 : Int) = (11229266927914989807988907259025513326616932036282361751402629522504212703 : Int) * 3724036745407431844862025 * 1067870625448147855785577420018719086969129106748125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH3) = N3.frac (11229266927914989807988907259025513326616932036282361751402629522504212703) (3976789448510119206138754536361311999932439081792509923834149930537052453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3976789448510119206138754536361311999932439081792509923834149930537052453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3976789448510119206138754536361311999932439081792509923834149930537052453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3976789448510119206138754536361311999932439081792509923834149930537052453125 + (11229266927914989807988907259025513326616932036282361751402629522504212703 : Int) * 5) * (3976789448510119206138754536361311999932439081792509923834149930537052453125 : Int) = (806587156629938831035739814531287913313104748394784346518232615629914703328 : Int) * 5 * 3976789448510119206138754536361311999932439081792509923834149930537052453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH3)) = N3.frac (806587156629938831035739814531287913313104748394784346518232615629914703328) (3976789448510119206138754536361311999932439081792509923834149930537052453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3976789448510119206138754536361311999932439081792509923834149930537052453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3976789448510119206138754536361311999932439081792509923834149930537052453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (806587156629938831035739814531287913313104748394784346518232615629914703328 : Int) * 3976789448510119206138754536361311999932439081792509923834149930537052453125 = (806587156629938831035739814531287913313104748394784346518232615629914703328 : Int) * 3976789448510119206138754536361311999932439081792509923834149930537052453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH3)) = q11EdgeS005G028082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 2 3 q11EdgeS005G028082E0LogH3 q11EdgeS005G028082E0LogH2 q11EdgeS005G028082E0LogH3_exact hBridge32
theorem q11EdgeS005G028082E0LogH1_exact : hsum (q11EdgeS005G028082E0LogY ^ 2) 1 5 = q11EdgeS005G028082E0LogH1 := by
  have hBridge1 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge8 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E0LogH1 = N3.frac (4995042658991773103411284115326177599348643031470817510458972240159559674337967186002067520838276527) (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125) := by simp only [q11EdgeS005G028082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E0LogH2 = N3.frac (806587156629938831035739814531287913313104748394784346518232615629914703328) (3976789448510119206138754536361311999932439081792509923834149930537052453125) := by simp only [q11EdgeS005G028082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3976789448510119206138754536361311999932439081792509923834149930537052453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72493898327535090702409 : Int) * (806587156629938831035739814531287913313104748394784346518232615629914703328 : Int) * (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 : Int) = (58472647325026406869529346288234641534424719581474533995747050060420826706565064902852536369917152 : Int) * 3724036745407431844862025 * 3976789448510119206138754536361311999932439081792509923834149930537052453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH2) = N3.frac (58472647325026406869529346288234641534424719581474533995747050060420826706565064902852536369917152) (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 + (58472647325026406869529346288234641534424719581474533995747050060420826706565064902852536369917152 : Int) * 3) * (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 : Int) = (4995042658991773103411284115326177599348643031470817510458972240159559674337967186002067520838276527 : Int) * 3 * 14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH2)) = N3.frac (4995042658991773103411284115326177599348643031470817510458972240159559674337967186002067520838276527) (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4995042658991773103411284115326177599348643031470817510458972240159559674337967186002067520838276527 : Int) * 14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 = (4995042658991773103411284115326177599348643031470817510458972240159559674337967186002067520838276527 : Int) * 14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH2)) = q11EdgeS005G028082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 1 4 q11EdgeS005G028082E0LogH2 q11EdgeS005G028082E0LogH1 q11EdgeS005G028082E0LogH2_exact hBridge32
theorem q11EdgeS005G028082E0LogH0_exact : hsum (q11EdgeS005G028082E0LogY ^ 2) 0 6 = q11EdgeS005G028082E0LogH0 := by
  have hBridge1 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge8 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082E0LogH0 = N3.frac (55514014473832727791591483927559315050376401728812975770745867982399323227782565313768645103968649463460980844352150377756668) (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125) := by simp only [q11EdgeS005G028082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082E0LogH1 = N3.frac (4995042658991773103411284115326177599348643031470817510458972240159559674337967186002067520838276527) (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125) := by simp only [q11EdgeS005G028082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72493898327535090702409 : Int) * (4995042658991773103411284115326177599348643031470817510458972240159559674337967186002067520838276527 : Int) * (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 : Int) = (362110114662650132573113714450622759140012017882643052651374715517099493448509035242273834621054011820500268960325407053543 : Int) * 3724036745407431844862025 * 14809710035000240089625264307113828873442654935668028929389675570297416542894206363297644953405078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH1) = N3.frac (362110114662650132573113714450622759140012017882643052651374715517099493448509035242273834621054011820500268960325407053543) (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 + (362110114662650132573113714450622759140012017882643052651374715517099493448509035242273834621054011820500268960325407053543 : Int) * 1) * (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 : Int) = (55514014473832727791591483927559315050376401728812975770745867982399323227782565313768645103968649463460980844352150377756668 : Int) * 1 * 55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH1)) = N3.frac (55514014473832727791591483927559315050376401728812975770745867982399323227782565313768645103968649463460980844352150377756668) (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55514014473832727791591483927559315050376401728812975770745867982399323227782565313768645103968649463460980844352150377756668 : Int) * 55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 = (55514014473832727791591483927559315050376401728812975770745867982399323227782565313768645103968649463460980844352150377756668 : Int) * 55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082E0LogY ^ 2) * q11EdgeS005G028082E0LogH1)) = q11EdgeS005G028082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 0 5 q11EdgeS005G028082E0LogH1 q11EdgeS005G028082E0LogH0 q11EdgeS005G028082E0LogH1_exact hBridge32
theorem q11EdgeS005G028082E0LogP0_exact : (q11EdgeS005G028082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082E0LogP0 := by
  have hBridge1 : q11EdgeS005G028082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082E0LogP1_exact : (q11EdgeS005G028082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082E0LogP1 := by
  have hBridge1 : q11EdgeS005G028082E0LogP1 = N3.frac (72493898327535090702409) (3724036745407431844862025) := by simp only [q11EdgeS005G028082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge10 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (72493898327535090702409 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1 * 3724036745407431844862025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E0LogP0 * (q11EdgeS005G028082E0LogY ^ 2)) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72493898327535090702409 : Int) * 3724036745407431844862025 = (72493898327535090702409 : Int) * 3724036745407431844862025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E0LogP0 * (q11EdgeS005G028082E0LogY ^ 2)) = q11EdgeS005G028082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 0 q11EdgeS005G028082E0LogP0 q11EdgeS005G028082E0LogP1 q11EdgeS005G028082E0LogP0_exact hBridge19
theorem q11EdgeS005G028082E0LogP2_exact : (q11EdgeS005G028082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082E0LogP2 := by
  have hBridge1 : q11EdgeS005G028082E0LogP2 = N3.frac (5255365294722995020881608441999290556998403281) (13868449681144777347864641818424923207391287100625) := by simp only [q11EdgeS005G028082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E0LogP1 = N3.frac (72493898327535090702409) (3724036745407431844862025) := by simp only [q11EdgeS005G028082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge10 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge9.trans hBridge8
  have hInt11 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13868449681144777347864641818424923207391287100625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (72493898327535090702409 : Int) * (72493898327535090702409 : Int) * (13868449681144777347864641818424923207391287100625 : Int) = (5255365294722995020881608441999290556998403281 : Int) * 3724036745407431844862025 * 3724036745407431844862025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E0LogP1 * (q11EdgeS005G028082E0LogY ^ 2)) = N3.frac (5255365294722995020881608441999290556998403281) (13868449681144777347864641818424923207391287100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13868449681144777347864641818424923207391287100625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13868449681144777347864641818424923207391287100625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5255365294722995020881608441999290556998403281 : Int) * 13868449681144777347864641818424923207391287100625 = (5255365294722995020881608441999290556998403281 : Int) * 13868449681144777347864641818424923207391287100625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E0LogP1 * (q11EdgeS005G028082E0LogY ^ 2)) = q11EdgeS005G028082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 1 q11EdgeS005G028082E0LogP1 q11EdgeS005G028082E0LogP2 q11EdgeS005G028082E0LogP1_exact hBridge19
theorem q11EdgeS005G028082E0LogP3_exact : (q11EdgeS005G028082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082E0LogP3 := by
  have hBridge1 : q11EdgeS005G028082E0LogP3 = N3.frac (380981917349705287779687773005329195728832550274581167349321740203929) (51646616214417132547256552420276779219901806257045583426417531565416265625) := by simp only [q11EdgeS005G028082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E0LogP2 = N3.frac (5255365294722995020881608441999290556998403281) (13868449681144777347864641818424923207391287100625) := by simp only [q11EdgeS005G028082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge10 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge9.trans hBridge8
  have hInt11 : (13868449681144777347864641818424923207391287100625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51646616214417132547256552420276779219901806257045583426417531565416265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5255365294722995020881608441999290556998403281 : Int) * (72493898327535090702409 : Int) * (51646616214417132547256552420276779219901806257045583426417531565416265625 : Int) = (380981917349705287779687773005329195728832550274581167349321740203929 : Int) * 13868449681144777347864641818424923207391287100625 * 3724036745407431844862025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E0LogP2 * (q11EdgeS005G028082E0LogY ^ 2)) = N3.frac (380981917349705287779687773005329195728832550274581167349321740203929) (51646616214417132547256552420276779219901806257045583426417531565416265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51646616214417132547256552420276779219901806257045583426417531565416265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51646616214417132547256552420276779219901806257045583426417531565416265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (380981917349705287779687773005329195728832550274581167349321740203929 : Int) * 51646616214417132547256552420276779219901806257045583426417531565416265625 = (380981917349705287779687773005329195728832550274581167349321740203929 : Int) * 51646616214417132547256552420276779219901806257045583426417531565416265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E0LogP2 * (q11EdgeS005G028082E0LogY ^ 2)) = q11EdgeS005G028082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 2 q11EdgeS005G028082E0LogP2 q11EdgeS005G028082E0LogP3 q11EdgeS005G028082E0LogP2_exact hBridge19
theorem q11EdgeS005G028082E0LogP4_exact : (q11EdgeS005G028082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082E0LogP4 := by
  have hBridge1 : q11EdgeS005G028082E0LogP4 = N3.frac (27618864380978912317474742378180564558830800110256419130350670769409568918562237583511564961) (192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625) := by simp only [q11EdgeS005G028082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E0LogP3 = N3.frac (380981917349705287779687773005329195728832550274581167349321740203929) (51646616214417132547256552420276779219901806257045583426417531565416265625) := by simp only [q11EdgeS005G028082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge10 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge9.trans hBridge8
  have hInt11 : (51646616214417132547256552420276779219901806257045583426417531565416265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (380981917349705287779687773005329195728832550274581167349321740203929 : Int) * (72493898327535090702409 : Int) * (192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625 : Int) = (27618864380978912317474742378180564558830800110256419130350670769409568918562237583511564961 : Int) * 51646616214417132547256552420276779219901806257045583426417531565416265625 * 3724036745407431844862025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E0LogP3 * (q11EdgeS005G028082E0LogY ^ 2)) = N3.frac (27618864380978912317474742378180564558830800110256419130350670769409568918562237583511564961) (192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27618864380978912317474742378180564558830800110256419130350670769409568918562237583511564961 : Int) * 192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625 = (27618864380978912317474742378180564558830800110256419130350670769409568918562237583511564961 : Int) * 192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E0LogP3 * (q11EdgeS005G028082E0LogY ^ 2)) = q11EdgeS005G028082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 3 q11EdgeS005G028082E0LogP3 q11EdgeS005G028082E0LogP4 q11EdgeS005G028082E0LogP3_exact hBridge19
theorem q11EdgeS005G028082E0LogP5_exact : (q11EdgeS005G028082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082E0LogP5 := by
  have hBridge1 : q11EdgeS005G028082E0LogP5 = N3.frac (2002199146356665659815418836525314412279596590594206182369519868571388596355637865103544924138333662338756322691049) (716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625) := by simp only [q11EdgeS005G028082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E0LogP4 = N3.frac (27618864380978912317474742378180564558830800110256419130350670769409568918562237583511564961) (192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625) := by simp only [q11EdgeS005G028082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge10 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge9.trans hBridge8
  have hInt11 : (192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27618864380978912317474742378180564558830800110256419130350670769409568918562237583511564961 : Int) * (72493898327535090702409 : Int) * (716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625 : Int) = (2002199146356665659815418836525314412279596590594206182369519868571388596355637865103544924138333662338756322691049 : Int) * 192333896558444676488639796196283491862891622541143232849216565848018396660963719003865518875390625 * 3724036745407431844862025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E0LogP4 * (q11EdgeS005G028082E0LogY ^ 2)) = N3.frac (2002199146356665659815418836525314412279596590594206182369519868571388596355637865103544924138333662338756322691049) (716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2002199146356665659815418836525314412279596590594206182369519868571388596355637865103544924138333662338756322691049 : Int) * 716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625 = (2002199146356665659815418836525314412279596590594206182369519868571388596355637865103544924138333662338756322691049 : Int) * 716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E0LogP4 * (q11EdgeS005G028082E0LogY ^ 2)) = q11EdgeS005G028082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 4 q11EdgeS005G028082E0LogP4 q11EdgeS005G028082E0LogP5 q11EdgeS005G028082E0LogP4_exact hBridge19
theorem q11EdgeS005G028082E0LogP6_exact : (q11EdgeS005G028082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082E0LogP6 := by
  have hBridge1 : q11EdgeS005G028082E0LogP6 = N3.frac (145147221347457670968978031143136578876029695568888487854531008684830524383878799813432157900566781643760417467256963789387266274507037041) (2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625) := by simp only [q11EdgeS005G028082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082E0LogP5 = N3.frac (2002199146356665659815418836525314412279596590594206182369519868571388596355637865103544924138333662338756322691049) (716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625) := by simp only [q11EdgeS005G028082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge10 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge9.trans hBridge8
  have hInt11 : (716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2002199146356665659815418836525314412279596590594206182369519868571388596355637865103544924138333662338756322691049 : Int) * (72493898327535090702409 : Int) * (2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625 : Int) = (145147221347457670968978031143136578876029695568888487854531008684830524383878799813432157900566781643760417467256963789387266274507037041 : Int) * 716258498171039969597641171598814185600472593648445879455772639829639269277065665954887938562955785086240007472621103515625 * 3724036745407431844862025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082E0LogP5 * (q11EdgeS005G028082E0LogY ^ 2)) = N3.frac (145147221347457670968978031143136578876029695568888487854531008684830524383878799813432157900566781643760417467256963789387266274507037041) (2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (145147221347457670968978031143136578876029695568888487854531008684830524383878799813432157900566781643760417467256963789387266274507037041 : Int) * 2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625 = (145147221347457670968978031143136578876029695568888487854531008684830524383878799813432157900566781643760417467256963789387266274507037041 : Int) * 2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082E0LogP5 * (q11EdgeS005G028082E0LogY ^ 2)) = q11EdgeS005G028082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0LogY ^ 2) 5 q11EdgeS005G028082E0LogP5 q11EdgeS005G028082E0LogP6 q11EdgeS005G028082E0LogP5_exact hBridge19
def q11EdgeS005G028082E0LogPositive : QI := ⟨((-267737672529 : Rat) / 274877906944), ((-1070950690079 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082E0LogPositive_exact : logPos q11EdgeS005G028082E0LogArgument q11EdgeS005G028082E0LogK = q11EdgeS005G028082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082E0LogArgument q11EdgeS005G028082E0LogK q11EdgeS005G028082E0LogDown q11EdgeS005G028082E0LogUp q11EdgeS005G028082E0LogY q11EdgeS005G028082E0LogH0 q11EdgeS005G028082E0LogP6 q11EdgeS005G028082E0LogPositive
    q11EdgeS005G028082E0LogDown_exact q11EdgeS005G028082E0LogUp_exact q11EdgeS005G028082E0LogY_exact q11EdgeS005G028082E0LogH0_exact q11EdgeS005G028082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E0LogDown = N3.frac (830264718179) (1099511627776) := by simp only [q11EdgeS005G028082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082E0LogUp = N3.frac (207566179545) (274877906944) := by simp only [q11EdgeS005G028082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082E0LogY = N3.frac (-269246909597) (1929776345955) := by simp only [q11EdgeS005G028082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082E0LogH0 = N3.frac (55514014473832727791591483927559315050376401728812975770745867982399323227782565313768645103968649463460980844352150377756668) (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125) := by simp only [q11EdgeS005G028082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082E0LogP6 = N3.frac (145147221347457670968978031143136578876029695568888487854531008684830524383878799813432157900566781643760417467256963789387266274507037041) (2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625) := by simp only [q11EdgeS005G028082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (830264718179 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1929776345955 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-269246909597 : Int) * 1 < (0 : Int) * 1929776345955 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082E0LogY) = N3.frac (269246909597) (1929776345955) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-269246909597) (1929776345955))
  have hInt18 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-269246909597 : Int) * (55514014473832727791591483927559315050376401728812975770745867982399323227782565313768645103968649463460980844352150377756668 : Int) * (106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 : Int) = (-14946976836402589981802541729798641396223936537099861797466564113918367368264754601809014327681423628010661264136232160792398988659942796 : Int) * 1929776345955 * 55151904359170077659018370213108692291236389710930332718094493266882223734334056278526371269347595451640480575391824970703125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0) = N3.frac (-14946976836402589981802541729798641396223936537099861797466564113918367368264754601809014327681423628010661264136232160792398988659942796) (106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-14946976836402589981802541729798641396223936537099861797466564113918367368264754601809014327681423628010661264136232160792398988659942796 : Int) * (106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 : Int) = (-29893953672805179963605083459597282792447873074199723594933128227836734736529509203618028655362847256021322528272464321584797977319885592 : Int) * 1 * 106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) = N3.frac (-29893953672805179963605083459597282792447873074199723594933128227836734736529509203618028655362847256021322528272464321584797977319885592) (106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5147433256397179848163215110280766811275603306650987420350387405732138790505179863953788182899867768398593398901413013076927940450505443058995567381922607421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (269246909597 : Int) * (145147221347457670968978031143136578876029695568888487854531008684830524383878799813432157900566781643760417467256963789387266274507037041 : Int) * (5147433256397179848163215110280766811275603306650987420350387405732138790505179863953788182899867768398593398901413013076927940450505443058995567381922607421875 : Int) = (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477 : Int) * 1929776345955 * 2667372966399294662953228762455596035990641750912292661681034293031895901211142308979410397853400383788306842565001996864746019800897183320556640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) = N3.frac (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477) (5147433256397179848163215110280766811275603306650987420350387405732138790505179863953788182899867768398593398901413013076927940450505443058995567381922607421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1929776345955 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-269246909597 : Int) * (-269246909597 : Int) * (3724036745407431844862025 : Int) = (72493898327535090702409 : Int) * 1929776345955 * 1929776345955 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) = N3.frac (72493898327535090702409) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082E0LogY ^ 2) = (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogY) := pow_two q11EdgeS005G028082E0LogY
  have hBridge39 : (q11EdgeS005G028082E0LogY ^ 2) = N3.frac (72493898327535090702409) (3724036745407431844862025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3724036745407431844862025 - (72493898327535090702409 : Int) * 1) * (3724036745407431844862025 : Int) = (3651542847079896754159616 : Int) * 1 * 3724036745407431844862025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2)) = N3.frac (3651542847079896754159616) (3724036745407431844862025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5147433256397179848163215110280766811275603306650987420350387405732138790505179863953788182899867768398593398901413013076927940450505443058995567381922607421875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3724036745407431844862025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5047230833959426924195868814713145419529800653345354503421798972043288638962790247868137930321751475819010923979919049804211451793151335484030661427200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3651542847079896754159616 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477 : Int) * 3724036745407431844862025 * (5047230833959426924195868814713145419529800653345354503421798972043288638962790247868137930321751475819010923979919049804211451793151335484030661427200000000000 : Int) = (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477 : Int) * 5147433256397179848163215110280766811275603306650987420350387405732138790505179863953788182899867768398593398901413013076927940450505443058995567381922607421875 * (3651542847079896754159616 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))) = N3.frac (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477) (5047230833959426924195868814713145419529800653345354503421798972043288638962790247868137930321751475819010923979919049804211451793151335484030661427200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5047230833959426924195868814713145419529800653345354503421798972043288638962790247868137930321751475819010923979919049804211451793151335484030661427200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2523615416979713462097934407356572709764900326672677251710899486021644319481395123934068965160875737909505461989959524902105725896575667742015330713600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477 : Int) * (2523615416979713462097934407356572709764900326672677251710899486021644319481395123934068965160875737909505461989959524902105725896575667742015330713600000000000 : Int) = (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477 : Int) * 1 * 5047230833959426924195868814713145419529800653345354503421798972043288638962790247868137930321751475819010923979919049804211451793151335484030661427200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2)))) = N3.frac (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477) (2523615416979713462097934407356572709764900326672677251710899486021644319481395123934068965160875737909505461989959524902105725896575667742015330713600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G028082E0LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G028082E0LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G028082E0LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G028082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((207566179545 : Int) * 1099511627776 - (830264718179 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082E0LogUp - q11EdgeS005G028082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (830264718179 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (830264718179 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (830264718179 : Int) = (1 : Int) * 1099511627776 * (830264718179 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082E0LogUp - q11EdgeS005G028082E0LogDown) / q11EdgeS005G028082E0LogDown) = N3.frac (1) (830264718179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2523615416979713462097934407356572709764900326672677251710899486021644319481395123934068965160875737909505461989959524902105725896575667742015330713600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (38863677421487587316308189873291219730379465030759229676347852084733322520013484908584662063477486363806384114645376683492428178807265283227036092989440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-29893953672805179963605083459597282792447873074199723594933128227836734736529509203618028655362847256021322528272464321584797977319885592 : Int) * 2523615416979713462097934407356572709764900326672677251710899486021644319481395123934068965160875737909505461989959524902105725896575667742015330713600000000000 - (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477 : Int) * 106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375) * (38863677421487587316308189873291219730379465030759229676347852084733322520013484908584662063477486363806384114645376683492428178807265283227036092989440000000000 : Int) = (-10915905271088795106890170944806679169156289092130898861170819692220685910406799173337827749700542519118557557753559444082258067886402942153147914733950166355413 : Int) * 106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 * 2523615416979713462097934407356572709764900326672677251710899486021644319481395123934068965160875737909505461989959524902105725896575667742015330713600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))))) = N3.frac (-10915905271088795106890170944806679169156289092130898861170819692220685910406799173337827749700542519118557557753559444082258067886402942153147914733950166355413) (38863677421487587316308189873291219730379465030759229676347852084733322520013484908584662063477486363806384114645376683492428178807265283227036092989440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (38863677421487587316308189873291219730379465030759229676347852084733322520013484908584662063477486363806384114645376683492428178807265283227036092989440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1897640499096073599429110833656797838397434815955040511540422465074869263672533442801985452318236638857733599347918783373653719668323500157570121728000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-10915905271088795106890170944806679169156289092130898861170819692220685910406799173337827749700542519118557557753559444082258067886402942153147914733950166355413 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 38863677421487587316308189873291219730379465030759229676347852084733322520013484908584662063477486363806384114645376683492428178807265283227036092989440000000000) * (1897640499096073599429110833656797838397434815955040511540422465074869263672533442801985452318236638857733599347918783373653719668323500157570121728000000000000000000000 : Int) = (-1848347348729693434525838293362281594730308684280284582593038760370734155223160958602538200923967540491321983978283225664143195496119384090636995681189961072589785224929 : Int) * 38863677421487587316308189873291219730379465030759229676347852084733322520013484908584662063477486363806384114645376683492428178807265283227036092989440000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))))) + ((q11EdgeS005G028082E0LogK : Rat) * L2.hi)) = N3.frac (-1848347348729693434525838293362281594730308684280284582593038760370734155223160958602538200923967540491321983978283225664143195496119384090636995681189961072589785224929) (1897640499096073599429110833656797838397434815955040511540422465074869263672533442801985452318236638857733599347918783373653719668323500157570121728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2523615416979713462097934407356572709764900326672677251710899486021644319481395123934068965160875737909505461989959524902105725896575667742015330713600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-29893953672805179963605083459597282792447873074199723594933128227836734736529509203618028655362847256021322528272464321584797977319885592 : Int) * 2523615416979713462097934407356572709764900326672677251710899486021644319481395123934068965160875737909505461989959524902105725896575667742015330713600000000000 + (39080440784394684061168599342675145019658227313123950175142942982197786064052319337572028684546533572298800180933515436969855830635163187918457382477 : Int) * 106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375) * (64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000 : Int) = (-18193175449808529217884691126204477182336491042542375766544336711377138777591845604275027190172206726057540539544593997515842987379552304282641480910102798291869 : Int) * 106430840466698868361194050922072306851030636805485496196296774326971328333387949800487946480267297847432344515139791884342401489599609375 * 2523615416979713462097934407356572709764900326672677251710899486021644319481395123934068965160875737909505461989959524902105725896575667742015330713600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))))) = N3.frac (-18193175449808529217884691126204477182336491042542375766544336711377138777591845604275027190172206726057540539544593997515842987379552304282641480910102798291869) (64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (830264718179 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-18193175449808529217884691126204477182336491042542375766544336711377138777591845604275027190172206726057540539544593997515842987379552304282641480910102798291869 : Int) * 830264718179 + (1 : Int) * 64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000) * (64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000 : Int) = (-18193175449730514586786619230022454771376267605320410398399506568304639229082894689557744300909514808408483028531386425502594068678923512156530418484502798291869 : Int) * 64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000 * 830264718179 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))))) + ((q11EdgeS005G028082E0LogUp - q11EdgeS005G028082E0LogDown) / q11EdgeS005G028082E0LogDown)) = N3.frac (-18193175449730514586786619230022454771376267605320410398399506568304639229082894689557744300909514808408483028531386425502594068678923512156530418484502798291869) (64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (632546833032024533143036944552265946132478271985013503846807488358289754557511147600661817439412212952577866449306261124551239889441166719190040576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-18193175449730514586786619230022454771376267605320410398399506568304639229082894689557744300909514808408483028531386425502594068678923512156530418484502798291869 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000) * (632546833032024533143036944552265946132478271985013503846807488358289754557511147600661817439412212952577866449306261124551239889441166719190040576000000000000000000000 : Int) = (-616115782889544843493361086651120331484861411706515045729881813087955304302358825203321417045052215336592152167594976993117588427194511305884172847147048341522138107317 : Int) * 64772795702479312193846983122152032883965775051265382793913086807888870866689141514307770105795810606343973524408961139154046964678775472045060154982400000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))))) + ((q11EdgeS005G028082E0LogUp - q11EdgeS005G028082E0LogDown) / q11EdgeS005G028082E0LogDown)) + ((q11EdgeS005G028082E0LogK : Rat) * L2.lo)) = N3.frac (-616115782889544843493361086651120331484861411706515045729881813087955304302358825203321417045052215336592152167594976993117588427194511305884172847147048341522138107317) (632546833032024533143036944552265946132478271985013503846807488358289754557511147600661817439412212952577866449306261124551239889441166719190040576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1897640499096073599429110833656797838397434815955040511540422465074869263672533442801985452318236638857733599347918783373653719668323500157570121728000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1070950690116 : Int) * 1897640499096073599429110833656797838397434815955040511540422465074869263672533442801985452318236638857733599347918783373653719668323500157570121728000000000000000000000 ≤ (-1848347348729693434525838293362281594730308684280284582593038760370734155223160958602538200923967540491321983978283225664143195496119384090636995681189961072589785224929 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-1848347348729693434525838293362281594730308684280284582593038760370734155223160958602538200923967540491321983978283225664143195496119384090636995681189961072589785224929 : Int) * 1099511627776 < ((-1070950690116 : Int)+1) * 1897640499096073599429110833656797838397434815955040511540422465074869263672533442801985452318236638857733599347918783373653719668323500157570121728000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))))) + ((q11EdgeS005G028082E0LogK : Rat) * L2.hi))) = N3.frac (-1070950690116) 1099511627776 := root129_rdn_cert (-1070950690116 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (632546833032024533143036944552265946132478271985013503846807488358289754557511147600661817439412212952577866449306261124551239889441166719190040576000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1070950690079 : Int)-1) * 632546833032024533143036944552265946132478271985013503846807488358289754557511147600661817439412212952577866449306261124551239889441166719190040576000000000000000000000 < (-616115782889544843493361086651120331484861411706515045729881813087955304302358825203321417045052215336592152167594976993117588427194511305884172847147048341522138107317 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-616115782889544843493361086651120331484861411706515045729881813087955304302358825203321417045052215336592152167594976993117588427194511305884172847147048341522138107317 : Int) * 1099511627776 ≤ (-1070950690079 : Int) * 632546833032024533143036944552265946132478271985013503846807488358289754557511147600661817439412212952577866449306261124551239889441166719190040576000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))))) + ((q11EdgeS005G028082E0LogUp - q11EdgeS005G028082E0LogDown) / q11EdgeS005G028082E0LogDown)) + ((q11EdgeS005G028082E0LogK : Rat) * L2.lo))) = N3.frac (-1070950690079) 1099511627776 := root129_rup_cert (-1070950690079 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082E0LogPositive.lo = N3.frac (-267737672529) (274877906944) := by simp only [q11EdgeS005G028082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082E0LogPositive.hi = N3.frac (-1070950690079) (1099511627776) := by simp only [q11EdgeS005G028082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1070950690116 : Int) * 274877906944 = (-267737672529 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))))) + ((q11EdgeS005G028082E0LogK : Rat) * L2.hi))) = q11EdgeS005G028082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1070950690079 : Int) * 1099511627776 = (-1070950690079 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082E0LogY * q11EdgeS005G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082E0LogY) * q11EdgeS005G028082E0LogP6) / ((1 : Rat) - (q11EdgeS005G028082E0LogY ^ 2))))) + ((q11EdgeS005G028082E0LogUp - q11EdgeS005G028082E0LogDown) / q11EdgeS005G028082E0LogDown)) + ((q11EdgeS005G028082E0LogK : Rat) * L2.lo))) = q11EdgeS005G028082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082E0LogValue : QI := ⟨((-267737672529 : Rat) / 274877906944), ((-1070950690079 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082E0LogValue_exact : logI q11EdgeS005G028082E0LogArgument = q11EdgeS005G028082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082E0LogArgument q11EdgeS005G028082E0LogK q11EdgeS005G028082E0LogPositive q11EdgeS005G028082E0LogValue q11EdgeS005G028082E0LogK_exact q11EdgeS005G028082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E0LogArgument = N3.frac (98035457127538140021023574201560900679857921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (98035457127538140021023574201560900679857921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082E0LogPositive.lo = N3.frac (-267737672529) (274877906944) := by simp only [q11EdgeS005G028082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082E0LogPositive.hi = N3.frac (-1070950690079) (1099511627776) := by simp only [q11EdgeS005G028082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082E0LogValue.lo = N3.frac (-267737672529) (274877906944) := by simp only [q11EdgeS005G028082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082E0LogValue.hi = N3.frac (-1070950690079) (1099511627776) := by simp only [q11EdgeS005G028082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-267737672529 : Int) * 274877906944 = (-267737672529 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082E0LogPositive.lo = q11EdgeS005G028082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1070950690079 : Int) * 1099511627776 = (-1070950690079 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082E0LogPositive.hi = q11EdgeS005G028082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082E0AtanMagnitude : Rat := ((775455904310786825089 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082E0AtanReduced : Rat := ((775455904310786825089 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082E0AtanRatio : Rat := ((775455904310786825089 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082E0AtanDown : Rat := ((43188825389 : Rat) / 549755813888)
def q11EdgeS005G028082E0AtanUp : Rat := ((86377650779 : Rat) / 1099511627776)
def q11EdgeS005G028082E0AtanIndex : Nat := 0
theorem q11EdgeS005G028082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082E0AtanArgument = q11EdgeS005G028082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082E0AtanArgument = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9870872568725000000000 ≤ (775455904310786825089 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G028082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082E0AtanMagnitude = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (775455904310786825089 : Int) * 9870872568725000000000 = (775455904310786825089 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082E0AtanArgument = q11EdgeS005G028082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082E0AtanMagnitude = q11EdgeS005G028082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G028082E0AtanMagnitude = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (775455904310786825089 : Int) * 1 ≤ (1 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082E0AtanReduced = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (775455904310786825089 : Int) * 9870872568725000000000 = (775455904310786825089 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082E0AtanMagnitude = q11EdgeS005G028082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082E0AtanIndex_exact : atIdx q11EdgeS005G028082E0AtanReduced = q11EdgeS005G028082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G028082E0AtanReduced = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (775455904310786825089 : Int) * 8 < (1 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G028082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G028082E0AtanIndex]
theorem q11EdgeS005G028082E0AtanRatio_exact : (q11EdgeS005G028082E0AtanReduced - (q11EdgeS005G028082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082E0AtanReduced * ((q11EdgeS005G028082E0AtanIndex : Rat) / 4)) = q11EdgeS005G028082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G028082E0AtanReduced = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G028082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G028082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G028082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((775455904310786825089 : Int) * 1 - (0 : Int) * 9870872568725000000000) * (9870872568725000000000 : Int) = (775455904310786825089 : Int) * 9870872568725000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082E0AtanReduced - ((q11EdgeS005G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (775455904310786825089) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (775455904310786825089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9870872568725000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082E0AtanReduced * ((q11EdgeS005G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082E0AtanReduced * ((q11EdgeS005G028082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (775455904310786825089 : Int) * 1 * (9870872568725000000000 : Int) = (775455904310786825089 : Int) * 9870872568725000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082E0AtanReduced - ((q11EdgeS005G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082E0AtanReduced * ((q11EdgeS005G028082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (775455904310786825089) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082E0AtanRatio = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (775455904310786825089 : Int) * 9870872568725000000000 = (775455904310786825089 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082E0AtanReduced - ((q11EdgeS005G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082E0AtanReduced * ((q11EdgeS005G028082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082E0AtanDown_exact : rdn q11EdgeS005G028082E0AtanRatio = q11EdgeS005G028082E0AtanDown := by
  have hBridge1 : q11EdgeS005G028082E0AtanRatio = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9870872568725000000000 : Nat) := by decide +kernel
  have hInt3 : (86377650778 : Int) * 9870872568725000000000 ≤ (775455904310786825089 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (775455904310786825089 : Int) * 1099511627776 < ((86377650778 : Int)+1) * 9870872568725000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082E0AtanRatio) = N3.frac (86377650778) 1099511627776 := root129_rdn_cert (86377650778 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86377650778 : Int) * 549755813888 = (43188825389 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082E0AtanRatio) = q11EdgeS005G028082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082E0AtanUp_exact : rup q11EdgeS005G028082E0AtanRatio = q11EdgeS005G028082E0AtanUp := by
  have hBridge1 : q11EdgeS005G028082E0AtanRatio = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9870872568725000000000 : Nat) := by decide +kernel
  have hInt3 : ((86377650779 : Int)-1) * 9870872568725000000000 < (775455904310786825089 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (775455904310786825089 : Int) * 1099511627776 ≤ (86377650779 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082E0AtanRatio) = N3.frac (86377650779) 1099511627776 := root129_rup_cert (86377650779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082E0AtanUp = N3.frac (86377650779) (1099511627776) := by simp only [q11EdgeS005G028082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86377650779 : Int) * 1099511627776 = (86377650779 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082E0AtanRatio) = q11EdgeS005G028082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082E0AtanH0 : Rat := ((8719879564949279438133501015436063211592517764129387919205847821695928280662300502560732281018867742911933800935423242477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G028082E0AtanH1 : Rat := ((9601443558863678309698984043323493303985647991015940764128261128150007005139094510659191781607323 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G028082E0AtanH2 : Rat := ((19047704892689998445599606793085093329942474969971573203593630719819129117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G028082E0AtanH3 : Rat := ((8999852234282706617593596759985714858106593521199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G028082E0AtanH4 : Rat := ((3307758532193896451430095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G028082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082E0AtanP1 : Rat := ((1865274638481531001321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G028082E0AtanP2 : Rat := ((3479249476962406172581483698829204903745041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G028082E0AtanP3 : Rat := ((6489755810328107997658165497593219181621922028228791015618199161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G028082E0AtanP4 : Rat := ((12105176922943176920232811093931046535382483912134912217932485752078058709827132091681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G028082E0AtanP5 : Rat := ((22579479508697806189329901229739179293745971095060447528400292132791025544288264221985344385398885104110601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G028082E0AtanP6 : Rat := ((42116930477687437668326746722021521136721448167279586906068829802459000357782826243095681792861859802661644068416847032661103921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G028082E0AtanH6_exact : hsum (-q11EdgeS005G028082E0AtanDown ^ 2) 6 0 = q11EdgeS005G028082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge8 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (-1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082E0AtanH5_exact : hsum (-q11EdgeS005G028082E0AtanDown ^ 2) 5 1 = q11EdgeS005G028082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge8 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (-1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1865274638481531001321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH6)) = q11EdgeS005G028082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E0AtanDown ^ 2) 5 0 q11EdgeS005G028082E0AtanH6 q11EdgeS005G028082E0AtanH5 q11EdgeS005G028082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d88f72fa74b210d : q11EdgeS005G028082E0AtanH4 = N3.frac (3307758532193896451430095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanH4_exact : hsum (-q11EdgeS005G028082E0AtanDown ^ 2) 4 2 = q11EdgeS005G028082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge8 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (-1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E0AtanH4 = N3.frac (3307758532193896451430095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d88f72fa74b210d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1865274638481531001321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1865274638481531001321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH5) = N3.frac (-1865274638481531001321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1865274638481531001321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307758532193896451430095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH5)) = N3.frac (3307758532193896451430095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307758532193896451430095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307758532193896451430095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH5)) = q11EdgeS005G028082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E0AtanDown ^ 2) 4 1 q11EdgeS005G028082E0AtanH5 q11EdgeS005G028082E0AtanH4 q11EdgeS005G028082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_09a256e3ed829872 : q11EdgeS005G028082E0AtanH3 = N3.frac (8999852234282706617593596759985714858106593521199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanH3_exact : hsum (-q11EdgeS005G028082E0AtanDown ^ 2) 3 3 = q11EdgeS005G028082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge8 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (-1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E0AtanH3 = N3.frac (8999852234282706617593596759985714858106593521199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_09a256e3ed829872
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E0AtanH4 = N3.frac (3307758532193896451430095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d88f72fa74b210d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1865274638481531001321 : Int) * (3307758532193896451430095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6169878100322169827386163206612332287784155495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH4) = N3.frac (-6169878100322169827386163206612332287784155495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6169878100322169827386163206612332287784155495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8999852234282706617593596759985714858106593521199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH4)) = N3.frac (8999852234282706617593596759985714858106593521199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8999852234282706617593596759985714858106593521199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8999852234282706617593596759985714858106593521199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH4)) = q11EdgeS005G028082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E0AtanDown ^ 2) 3 2 q11EdgeS005G028082E0AtanH4 q11EdgeS005G028082E0AtanH3 q11EdgeS005G028082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec68a518d2a24b8e : q11EdgeS005G028082E0AtanH2 = N3.frac (19047704892689998445599606793085093329942474969971573203593630719819129117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanH2_exact : hsum (-q11EdgeS005G028082E0AtanDown ^ 2) 2 4 = q11EdgeS005G028082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge8 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (-1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E0AtanH2 = N3.frac (19047704892689998445599606793085093329942474969971573203593630719819129117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec68a518d2a24b8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E0AtanH3 = N3.frac (8999852234282706617593596759985714858106593521199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_09a256e3ed829872
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1865274638481531001321 : Int) * (8999852234282706617593596759985714858106593521199 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16787196122688874633907291429364244850399820176947665463377285710503879 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH3) = N3.frac (-16787196122688874633907291429364244850399820176947665463377285710503879) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16787196122688874633907291429364244850399820176947665463377285710503879 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19047704892689998445599606793085093329942474969971573203593630719819129117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH3)) = N3.frac (19047704892689998445599606793085093329942474969971573203593630719819129117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19047704892689998445599606793085093329942474969971573203593630719819129117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19047704892689998445599606793085093329942474969971573203593630719819129117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH3)) = q11EdgeS005G028082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E0AtanDown ^ 2) 2 3 q11EdgeS005G028082E0AtanH3 q11EdgeS005G028082E0AtanH2 q11EdgeS005G028082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_76a02f319c246b66 : q11EdgeS005G028082E0AtanH1 = N3.frac (9601443558863678309698984043323493303985647991015940764128261128150007005139094510659191781607323) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanH1_exact : hsum (-q11EdgeS005G028082E0AtanDown ^ 2) 1 5 = q11EdgeS005G028082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge8 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (-1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E0AtanH1 = N3.frac (9601443558863678309698984043323493303985647991015940764128261128150007005139094510659191781607323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_76a02f319c246b66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E0AtanH2 = N3.frac (19047704892689998445599606793085093329942474969971573203593630719819129117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec68a518d2a24b8e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1865274638481531001321 : Int) * (19047704892689998445599606793085093329942474969971573203593630719819129117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-35529200857615226106680295058665650569522803210363725281243000891648398285279845889719196563557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH2) = N3.frac (-35529200857615226106680295058665650569522803210363725281243000891648398285279845889719196563557) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-35529200857615226106680295058665650569522803210363725281243000891648398285279845889719196563557 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9601443558863678309698984043323493303985647991015940764128261128150007005139094510659191781607323 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH2)) = N3.frac (9601443558863678309698984043323493303985647991015940764128261128150007005139094510659191781607323) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9601443558863678309698984043323493303985647991015940764128261128150007005139094510659191781607323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9601443558863678309698984043323493303985647991015940764128261128150007005139094510659191781607323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH2)) = q11EdgeS005G028082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E0AtanDown ^ 2) 1 4 q11EdgeS005G028082E0AtanH2 q11EdgeS005G028082E0AtanH1 q11EdgeS005G028082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5fd67945f0085e73 : q11EdgeS005G028082E0AtanH0 = N3.frac (8719879564949279438133501015436063211592517764129387919205847821695928280662300502560732281018867742911933800935423242477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanH0_exact : hsum (-q11EdgeS005G028082E0AtanDown ^ 2) 0 6 = q11EdgeS005G028082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge8 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (-1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082E0AtanH0 = N3.frac (8719879564949279438133501015436063211592517764129387919205847821695928280662300502560732281018867742911933800935423242477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5fd67945f0085e73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082E0AtanH1 = N3.frac (9601443558863678309698984043323493303985647991015940764128261128150007005139094510659191781607323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_76a02f319c246b66
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1865274638481531001321 : Int) * (9601443558863678309698984043323493303985647991015940764128261128150007005139094510659191781607323 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17909329163160271981498917171784585821965216489029533878365723629602979384920922626495403664411149593344022195016273683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH1) = N3.frac (-17909329163160271981498917171784585821965216489029533878365723629602979384920922626495403664411149593344022195016273683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17909329163160271981498917171784585821965216489029533878365723629602979384920922626495403664411149593344022195016273683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8719879564949279438133501015436063211592517764129387919205847821695928280662300502560732281018867742911933800935423242477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH1)) = N3.frac (8719879564949279438133501015436063211592517764129387919205847821695928280662300502560732281018867742911933800935423242477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8719879564949279438133501015436063211592517764129387919205847821695928280662300502560732281018867742911933800935423242477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8719879564949279438133501015436063211592517764129387919205847821695928280662300502560732281018867742911933800935423242477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082E0AtanDown ^ 2)) * q11EdgeS005G028082E0AtanH1)) = q11EdgeS005G028082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082E0AtanDown ^ 2) 0 5 q11EdgeS005G028082E0AtanH1 q11EdgeS005G028082E0AtanH0 q11EdgeS005G028082E0AtanH1_exact hBridge33
theorem q11EdgeS005G028082E0AtanP0_exact : (q11EdgeS005G028082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G028082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb67cf12dcdd32cb : q11EdgeS005G028082E0AtanP1 = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanP1_exact : (q11EdgeS005G028082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G028082E0AtanP1 = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cb67cf12dcdd32cb
  have hBridge2 : q11EdgeS005G028082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge10 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1865274638481531001321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E0AtanP0 * (q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1865274638481531001321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1865274638481531001321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E0AtanP0 * (q11EdgeS005G028082E0AtanDown ^ 2)) = q11EdgeS005G028082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0AtanDown ^ 2) 0 q11EdgeS005G028082E0AtanP0 q11EdgeS005G028082E0AtanP1 q11EdgeS005G028082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_46908bfd31deef42 : q11EdgeS005G028082E0AtanP2 = N3.frac (3479249476962406172581483698829204903745041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanP2_exact : (q11EdgeS005G028082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G028082E0AtanP2 = N3.frac (3479249476962406172581483698829204903745041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46908bfd31deef42
  have hBridge2 : q11EdgeS005G028082E0AtanP1 = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cb67cf12dcdd32cb
  have hBridge3 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge10 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1865274638481531001321 : Int) * (1865274638481531001321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3479249476962406172581483698829204903745041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E0AtanP1 * (q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (3479249476962406172581483698829204903745041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3479249476962406172581483698829204903745041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3479249476962406172581483698829204903745041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E0AtanP1 * (q11EdgeS005G028082E0AtanDown ^ 2)) = q11EdgeS005G028082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0AtanDown ^ 2) 1 q11EdgeS005G028082E0AtanP1 q11EdgeS005G028082E0AtanP2 q11EdgeS005G028082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0fc37f89c717dbd2 : q11EdgeS005G028082E0AtanP3 = N3.frac (6489755810328107997658165497593219181621922028228791015618199161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanP3_exact : (q11EdgeS005G028082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G028082E0AtanP3 = N3.frac (6489755810328107997658165497593219181621922028228791015618199161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0fc37f89c717dbd2
  have hBridge2 : q11EdgeS005G028082E0AtanP2 = N3.frac (3479249476962406172581483698829204903745041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46908bfd31deef42
  have hBridge3 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge10 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3479249476962406172581483698829204903745041 : Int) * (1865274638481531001321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6489755810328107997658165497593219181621922028228791015618199161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E0AtanP2 * (q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (6489755810328107997658165497593219181621922028228791015618199161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6489755810328107997658165497593219181621922028228791015618199161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6489755810328107997658165497593219181621922028228791015618199161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E0AtanP2 * (q11EdgeS005G028082E0AtanDown ^ 2)) = q11EdgeS005G028082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0AtanDown ^ 2) 2 q11EdgeS005G028082E0AtanP2 q11EdgeS005G028082E0AtanP3 q11EdgeS005G028082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4014388b3199b3b7 : q11EdgeS005G028082E0AtanP4 = N3.frac (12105176922943176920232811093931046535382483912134912217932485752078058709827132091681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanP4_exact : (q11EdgeS005G028082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G028082E0AtanP4 = N3.frac (12105176922943176920232811093931046535382483912134912217932485752078058709827132091681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4014388b3199b3b7
  have hBridge2 : q11EdgeS005G028082E0AtanP3 = N3.frac (6489755810328107997658165497593219181621922028228791015618199161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0fc37f89c717dbd2
  have hBridge3 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge10 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6489755810328107997658165497593219181621922028228791015618199161 : Int) * (1865274638481531001321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (12105176922943176920232811093931046535382483912134912217932485752078058709827132091681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E0AtanP3 * (q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (12105176922943176920232811093931046535382483912134912217932485752078058709827132091681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12105176922943176920232811093931046535382483912134912217932485752078058709827132091681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (12105176922943176920232811093931046535382483912134912217932485752078058709827132091681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E0AtanP3 * (q11EdgeS005G028082E0AtanDown ^ 2)) = q11EdgeS005G028082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0AtanDown ^ 2) 3 q11EdgeS005G028082E0AtanP3 q11EdgeS005G028082E0AtanP4 q11EdgeS005G028082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ff4a6bbda380478 : q11EdgeS005G028082E0AtanP5 = N3.frac (22579479508697806189329901229739179293745971095060447528400292132791025544288264221985344385398885104110601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanP5_exact : (q11EdgeS005G028082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G028082E0AtanP5 = N3.frac (22579479508697806189329901229739179293745971095060447528400292132791025544288264221985344385398885104110601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ff4a6bbda380478
  have hBridge2 : q11EdgeS005G028082E0AtanP4 = N3.frac (12105176922943176920232811093931046535382483912134912217932485752078058709827132091681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4014388b3199b3b7
  have hBridge3 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge10 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12105176922943176920232811093931046535382483912134912217932485752078058709827132091681 : Int) * (1865274638481531001321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (22579479508697806189329901229739179293745971095060447528400292132791025544288264221985344385398885104110601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E0AtanP4 * (q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (22579479508697806189329901229739179293745971095060447528400292132791025544288264221985344385398885104110601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22579479508697806189329901229739179293745971095060447528400292132791025544288264221985344385398885104110601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (22579479508697806189329901229739179293745971095060447528400292132791025544288264221985344385398885104110601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E0AtanP4 * (q11EdgeS005G028082E0AtanDown ^ 2)) = q11EdgeS005G028082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0AtanDown ^ 2) 4 q11EdgeS005G028082E0AtanP4 q11EdgeS005G028082E0AtanP5 q11EdgeS005G028082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1934dc4a18bdb63 : q11EdgeS005G028082E0AtanP6 = N3.frac (42116930477687437668326746722021521136721448167279586906068829802459000357782826243095681792861859802661644068416847032661103921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanP6_exact : (q11EdgeS005G028082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G028082E0AtanP6 = N3.frac (42116930477687437668326746722021521136721448167279586906068829802459000357782826243095681792861859802661644068416847032661103921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b1934dc4a18bdb63
  have hBridge2 : q11EdgeS005G028082E0AtanP5 = N3.frac (22579479508697806189329901229739179293745971095060447528400292132791025544288264221985344385398885104110601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ff4a6bbda380478
  have hBridge3 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43188825389 : Int) * (43188825389 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1865274638481531001321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082E0AtanDown ^ 2) = (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanDown) := pow_two q11EdgeS005G028082E0AtanDown
  have hBridge10 : (q11EdgeS005G028082E0AtanDown ^ 2) = N3.frac (1865274638481531001321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22579479508697806189329901229739179293745971095060447528400292132791025544288264221985344385398885104110601 : Int) * (1865274638481531001321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (42116930477687437668326746722021521136721448167279586906068829802459000357782826243095681792861859802661644068416847032661103921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082E0AtanP5 * (q11EdgeS005G028082E0AtanDown ^ 2)) = N3.frac (42116930477687437668326746722021521136721448167279586906068829802459000357782826243095681792861859802661644068416847032661103921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42116930477687437668326746722021521136721448167279586906068829802459000357782826243095681792861859802661644068416847032661103921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (42116930477687437668326746722021521136721448167279586906068829802459000357782826243095681792861859802661644068416847032661103921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082E0AtanP5 * (q11EdgeS005G028082E0AtanDown ^ 2)) = q11EdgeS005G028082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082E0AtanDown ^ 2) 5 q11EdgeS005G028082E0AtanP5 q11EdgeS005G028082E0AtanP6 q11EdgeS005G028082E0AtanP5_exact hBridge19
def q11EdgeS005G028082E0AtanSeries : QI := ⟨((1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Rat) / (45045 * 2 ^ 507)), ((1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G028082E0AtanShifted : QI := ⟨((1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Rat) / (45045 * 2 ^ 507)), ((1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G028082E0AtanPositive : QI := ⟨((1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Rat) / (45045 * 2 ^ 507)), ((1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G028082E0AtanValue : QI := ⟨((86200607615 : Rat) / 1099511627776), ((86200607617 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d481ae076e392384 : q11EdgeS005G028082E0AtanSeries.lo = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2468290321444d22 : q11EdgeS005G028082E0AtanSeries.hi = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanSeries_exact : atser q11EdgeS005G028082E0AtanRatio = q11EdgeS005G028082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082E0AtanRatio q11EdgeS005G028082E0AtanDown q11EdgeS005G028082E0AtanUp q11EdgeS005G028082E0AtanH0 q11EdgeS005G028082E0AtanP6 q11EdgeS005G028082E0AtanSeries
    q11EdgeS005G028082E0AtanDown_exact q11EdgeS005G028082E0AtanUp_exact q11EdgeS005G028082E0AtanH0_exact q11EdgeS005G028082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E0AtanDown = N3.frac (43188825389) (549755813888) := by simp only [q11EdgeS005G028082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082E0AtanUp = N3.frac (86377650779) (1099511627776) := by simp only [q11EdgeS005G028082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082E0AtanH0 = N3.frac (8719879564949279438133501015436063211592517764129387919205847821695928280662300502560732281018867742911933800935423242477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5fd67945f0085e73
  have hBridge7 : q11EdgeS005G028082E0AtanP6 = N3.frac (42116930477687437668326746722021521136721448167279586906068829802459000357782826243095681792861859802661644068416847032661103921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b1934dc4a18bdb63
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (43188825389 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (43188825389 : Int) * (8719879564949279438133501015436063211592517764129387919205847821695928280662300502560732281018867742911933800935423242477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (376601355943703714294915803426922327739035810333864822446027401118931452365791081680142413852899557963108051332927079284151360848553 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanH0) = N3.frac (376601355943703714294915803426922327739035810333864822446027401118931452365791081680142413852899557963108051332927079284151360848553) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43188825389 : Int) * (42116930477687437668326746722021521136721448167279586906068829802459000357782826243095681792861859802661644068416847032661103921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1818980756321495105976185159975815597474035420827852142030257434753961129283771009795986267771817329614951743118522776159523197256052250269 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanP6) = N3.frac (1818980756321495105976185159975815597474035420827852142030257434753961129283771009795986267771817329614951743118522776159523197256052250269) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1818980756321495105976185159975815597474035420827852142030257434753961129283771009795986267771817329614951743118522776159523197256052250269 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1818980756321495105976185159975815597474035420827852142030257434753961129283771009795986267771817329614951743118522776159523197256052250269 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanP6) / (13 : Rat)) = N3.frac (1818980756321495105976185159975815597474035420827852142030257434753961129283771009795986267771817329614951743118522776159523197256052250269) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((376601355943703714294915803426922327739035810333864822446027401118931452365791081680142413852899557963108051332927079284151360848553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1818980756321495105976185159975815597474035420827852142030257434753961129283771009795986267771817329614951743118522776159523197256052250269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanH0) - ((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanP6) / (13 : Rat))) = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((376601355943703714294915803426922327739035810333864822446027401118931452365791081680142413852899557963108051332927079284151360848553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1818980756321495105976185159975815597474035420827852142030257434753961129283771009795986267771817329614951743118522776159523197256052250269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1479670084432230114474563404907161495162032075054119178212943656338099602281484624349264106314114337414427742459944199028022086243651791727208800093428912901 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanH0) + ((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanP6) / (13 : Rat))) = N3.frac (1479670084432230114474563404907161495162032075054119178212943656338099602281484624349264106314114337414427742459944199028022086243651791727208800093428912901) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((86377650779 : Int) * 549755813888 - (43188825389 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082E0AtanUp - q11EdgeS005G028082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1479670084432230114474563404907161495162032075054119178212943656338099602281484624349264106314114337414427742459944199028022086243651791727208800093428912901 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanH0) + ((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G028082E0AtanUp - q11EdgeS005G028082E0AtanDown)) = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G028082E0AtanSeries.lo = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d481ae076e392384
  have hBridge52 : q11EdgeS005G028082E0AtanSeries.hi = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2468290321444d22
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanH0) - ((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanP6) / (13 : Rat))) = q11EdgeS005G028082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanH0) + ((q11EdgeS005G028082E0AtanDown * q11EdgeS005G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G028082E0AtanUp - q11EdgeS005G028082E0AtanDown)) = q11EdgeS005G028082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_497a717681e36c52 : q11EdgeS005G028082E0AtanShifted.lo = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c60d3ec028f22cf : q11EdgeS005G028082E0AtanShifted.hi = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanShifted_exact : atanS q11EdgeS005G028082E0AtanReduced = q11EdgeS005G028082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082E0AtanReduced q11EdgeS005G028082E0AtanRatio q11EdgeS005G028082E0AtanIndex q11EdgeS005G028082E0AtanSeries q11EdgeS005G028082E0AtanShifted
    q11EdgeS005G028082E0AtanIndex_exact q11EdgeS005G028082E0AtanRatio_exact q11EdgeS005G028082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E0AtanSeries.lo = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d481ae076e392384
  have hBridge5 : q11EdgeS005G028082E0AtanSeries.hi = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2468290321444d22
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G028082E0AtanSeries.lo) = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G028082E0AtanSeries.hi) = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G028082E0AtanShifted.lo = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_497a717681e36c52
  have hBridge17 : q11EdgeS005G028082E0AtanShifted.hi = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c60d3ec028f22cf
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G028082E0AtanSeries.lo) = q11EdgeS005G028082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G028082E0AtanSeries.hi) = q11EdgeS005G028082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G028082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8e3f697e87da0b0c : q11EdgeS005G028082E0AtanPositive.lo = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65272dba4ff93332 : q11EdgeS005G028082E0AtanPositive.hi = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082E0AtanPositive_exact : atanP q11EdgeS005G028082E0AtanMagnitude = q11EdgeS005G028082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082E0AtanMagnitude q11EdgeS005G028082E0AtanReduced q11EdgeS005G028082E0AtanShifted q11EdgeS005G028082E0AtanPositive
    q11EdgeS005G028082E0AtanReduced_exact q11EdgeS005G028082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E0AtanMagnitude = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (775455904310786825089 : Int) * 1 ≤ (1 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082E0AtanShifted.lo = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_497a717681e36c52
  have hBridge10 : q11EdgeS005G028082E0AtanShifted.hi = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c60d3ec028f22cf
  have hBridge11 : q11EdgeS005G028082E0AtanPositive.lo = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e3f697e87da0b0c
  have hBridge12 : q11EdgeS005G028082E0AtanPositive.hi = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65272dba4ff93332
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G028082E0AtanShifted.lo = q11EdgeS005G028082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G028082E0AtanShifted.hi = q11EdgeS005G028082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G028082E0AtanValue_exact : atanI q11EdgeS005G028082E0AtanArgument = q11EdgeS005G028082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082E0AtanArgument q11EdgeS005G028082E0AtanMagnitude q11EdgeS005G028082E0AtanPositive q11EdgeS005G028082E0AtanValue
    q11EdgeS005G028082E0AtanMagnitude_exact q11EdgeS005G028082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E0AtanArgument = N3.frac (775455904310786825089) (9870872568725000000000) := by simp only [q11EdgeS005G028082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9870872568725000000000 ≤ (775455904310786825089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G028082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082E0AtanPositive.lo = N3.frac (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e3f697e87da0b0c
  have hBridge10 : q11EdgeS005G028082E0AtanPositive.hi = N3.frac (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65272dba4ff93332
  have hInt11 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (86200607615 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) ≤ (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7156110694583761379270195463505201774196568419011920753325590895143559484111142606492046418641236667508921463924990693227240233585650667888544596334640889856 rfl
  have hInt13 : (1479670084432217508937922096946077080198873442652028683147477319322755332597461779398638169781016451229592083765849967412442274880813006231451815651334548731 : Int) * 1099511627776 < ((86200607615 : Int)+1) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11717473936799497569177053162875496313688057624381340487285591143370404913847073755071716948887768485625374943950330061794864255516353495962614894899079675903 rfl
  have hBridge14 : (rdn q11EdgeS005G028082E0AtanPositive.lo) = N3.frac (86200607615) 1099511627776 := root129_rdn_cert (86200607615 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((86200607617 : Int)-1) * ((45045 * 2 ^ 507 : Nat) : Int) < (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7169970628695235907403828221792400757125105593700508649598970344457446915744328434082969357674674165301636505503111366825134230292311773136826159487072075775 rfl
  have hInt17 : (1479670084449395539700269443733160524363207999888402088776462165309101888078155140703650866855901347718687385506928379217519615702675895006563480368285094661 : Int) * 1099511627776 ≤ (86200607617 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11703614002688023041043420404588297330759520449692752591012211694056517482213887927480794009854330987832659902372209388196970258809692390714333331746648489984 rfl
  have hBridge18 : (rup q11EdgeS005G028082E0AtanPositive.hi) = N3.frac (86200607617) 1099511627776 := root129_rup_cert (86200607617 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G028082E0AtanValue.lo = N3.frac (86200607615) (1099511627776) := by simp only [q11EdgeS005G028082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G028082E0AtanValue.hi = N3.frac (86200607617) (1099511627776) := by simp only [q11EdgeS005G028082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (86200607615 : Int) * 1099511627776 = (86200607615 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G028082E0AtanPositive.lo) = q11EdgeS005G028082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (86200607617 : Int) * 1099511627776 = (86200607617 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G028082E0AtanPositive.hi) = q11EdgeS005G028082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G028082E0 : EV := ⟨⟨((-25877499927 : Rat) / 1099511627776), ((-6469374981 : Rat) / 274877906944)⟩, ⟨((-267737672529 : Rat) / 549755813888), ((-1070950690079 : Rat) / 2199023255552)⟩, ⟨((86200607615 : Rat) / 1099511627776), ((86200607617 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082E0AtU_exact : edge q11EdgeS005G028082E0U q11EdgeS005G028082Y = q11EdgeS005G028082E0 := by
  refine q11Edge082_exact q11EdgeS005G028082E0U q11EdgeS005G028082Y q11EdgeS005G028082E0LogArgument q11EdgeS005G028082E0AtanArgument q11EdgeS005G028082E0LogValue q11EdgeS005G028082E0AtanValue q11EdgeS005G028082E0
    q11EdgeS005G028082E0LogArgument_exact q11EdgeS005G028082E0AtanArgument_exact q11EdgeS005G028082E0LogValue_exact q11EdgeS005G028082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082E0U = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (16113808892737770805000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 16113808892737770805000 ≤ (775455904310786825089 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G028082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082E0LogValue.lo = N3.frac (-267737672529) (274877906944) := by simp only [q11EdgeS005G028082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082E0LogValue.hi = N3.frac (-1070950690079) (1099511627776) := by simp only [q11EdgeS005G028082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-267737672529 : Int) * (549755813888 : Int) = (-267737672529 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.lo) = N3.frac (-267737672529) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1070950690079 : Int) * (2199023255552 : Int) = (-1070950690079 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.hi) = N3.frac (-1070950690079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082E0AtanValue.lo = N3.frac (86200607615) (1099511627776) := by simp only [q11EdgeS005G028082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082E0AtanValue.hi = N3.frac (86200607617) (1099511627776) := by simp only [q11EdgeS005G028082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-267737672529 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-817493486417 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.lo) - (1 : Rat)) = N3.frac (-817493486417) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (775455904310786825089 : Int) * (-817493486417 : Int) * (8858660122662745281461579939840000 : Int) = (-633930150777672661142476976316113 : Int) * 16113808892737770805000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.lo) - (1 : Rat))) = N3.frac (-633930150777672661142476976316113) (8858660122662745281461579939840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (86200607615 : Int) * (55366625766642158009134874624 : Int) = (2658985040982283893252734375 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082E0AtanValue.lo) = N3.frac (2658985040982283893252734375) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-633930150777672661142476976316113 : Int) * 55366625766642158009134874624 + (2658985040982283893252734375 : Int) * 8858660122662745281461579939840000) * (8858660122662745281461579939840000 : Int) = (-208492544220507238222039476316113 : Int) * 8858660122662745281461579939840000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E0AtanValue.lo)) = N3.frac (-208492544220507238222039476316113) (8858660122662745281461579939840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1070950690079 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3269973945631 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.hi) - (1 : Rat)) = N3.frac (-3269973945631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (775455904310786825089 : Int) * (-3269973945631 : Int) * (35434640490650981125846319759360000 : Int) = (-2535720603081998776110408792736159 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2535720603081998776110408792736159) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (86200607617 : Int) * (55366625766642158009134874624 : Int) = (2658985041043976846807265625 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082E0AtanValue.hi) = N3.frac (2658985041043976846807265625) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2535720603081998776110408792736159 : Int) * 55366625766642158009134874624 + (2658985041043976846807265625 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (-833970176813853594153758792736159 : Int) * 35434640490650981125846319759360000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E0AtanValue.hi)) = N3.frac (-833970176813853594153758792736159) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8858660122662745281461579939840000 : Nat) := by decide +kernel
  have hInt79 : (-25877499927 : Int) * 8858660122662745281461579939840000 ≤ (-208492544220507238222039476316113 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-208492544220507238222039476316113 : Int) * 1099511627776 < ((-25877499927 : Int)+1) * 8858660122662745281461579939840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E0AtanValue.lo))) = N3.frac (-25877499927) 1099511627776 := root129_rdn_cert (-25877499927 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt83 : ((-25877499924 : Int)-1) * 35434640490650981125846319759360000 < (-833970176813853594153758792736159 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-833970176813853594153758792736159 : Int) * 1099511627776 ≤ (-25877499924 : Int) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E0AtanValue.hi))) = N3.frac (-25877499924) 1099511627776 := root129_rup_cert (-25877499924 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082E0.g.lo = N3.frac (-25877499927) (1099511627776) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-25877499927 : Int) * 1099511627776 = (-25877499927 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E0AtanValue.lo))) = q11EdgeS005G028082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082E0.g.hi = N3.frac (-6469374981) (274877906944) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-25877499924 : Int) * 274877906944 = (-6469374981 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082E0AtanValue.hi))) = q11EdgeS005G028082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082E0.l.lo = N3.frac (-267737672529) (549755813888) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-267737672529 : Int) * 549755813888 = (-267737672529 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.lo) = q11EdgeS005G028082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082E0.l.hi = N3.frac (-1070950690079) (2199023255552) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1070950690079 : Int) * 2199023255552 = (-1070950690079 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082E0LogValue.hi) = q11EdgeS005G028082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082E0.a.lo = N3.frac (86200607615) (1099511627776) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (86200607615 : Int) * 1099511627776 = (86200607615 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082E0AtanValue.lo = q11EdgeS005G028082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082E0.a.hi = N3.frac (86200607617) (1099511627776) := by simp only [q11EdgeS005G028082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (86200607617 : Int) * 1099511627776 = (86200607617 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082E0AtanValue.hi = q11EdgeS005G028082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082E0_exact : edge (q11EdgeS005G028082X) q11EdgeS005G028082Y = q11EdgeS005G028082E0 := by
  rw [q11EdgeS005G028082E0U_exact]
  exact q11EdgeS005G028082E0AtU_exact

end Li2Lean.P0.Q11Data
end
